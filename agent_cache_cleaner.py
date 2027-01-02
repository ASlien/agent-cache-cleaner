# -*- coding: utf-8 -*-
"""
智能体清理助手 (Agent Cleaner)
扫描并安全清理豆包工作 / WorkBuddy / WorkBuddy AI / 豆包 / 千问 / 千问办公 /
夸克 kbot / DeepSeek Harness / 其他智能体 / 模型与编码助手
（LobsterAI / Qoder / TRAE / Cline / Loomy / Raccoon / MiniMax Code / ZCode / Gemini）
在 C 盘产生的缓存、日志与临时文件。

安全设计：
1. 默认只扫描、不改动任何文件；清理必须用户勾选并二次确认。
2. 白名单式识别：只有明确判定为缓存/日志/临时/更新包的条目才允许清理，
   其余（凭据、配置、数据库、运行时、聊天记录、未知项）一律受保护、禁止勾选。
3. 清理前强制备份（可选关闭但需二次确认），并送入 Windows 回收站（可还原），
   每批最多 10 项，逐批校验；个别条目失败时跳过该条目并继续清理其余条目，
   失败条目与原因分析会在清理结束后弹窗列出（可右键打开所在文件夹）。
"""

import bisect
import ctypes
from ctypes import wintypes
import csv
import datetime
import hashlib
import json
import os
import queue
import re
import shutil
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
import tkinter as tk
from tkinter import ttk, messagebox, filedialog, font as tkfont
try:
    from PIL import Image as PILImage, ImageDraw as PILImageDraw, ImageFont as PILImageFont
    from PIL import ImageTk as PILImageTk
    HAS_PIL = True
except Exception:
    HAS_PIL = False

APP_TITLE = "智能体清理助手"
APP_VERSION = "2.8.3"
UPDATE_API = "https://api.github.com/repos/ASlien/agent-cleaner/releases/latest"
UPDATE_PAGE = "https://github.com/ASlien/agent-cleaner/releases"
UPDATE_SKIP_FILE = os.path.join(os.path.expanduser("~"), ".agent_cleaner_update.json")
CLEAN_HISTORY_FILE = os.path.join(os.path.expanduser("~"), ".agent_cleaner_history.json")
MAX_HISTORY_RECORDS = 200
BATCH_SIZE = 10
MAX_SCAN_DEPTH = 5
MAX_ENTRIES_PER_SCAN = 4000
DIR_STATS_MAX_FILES = 50000
MIN_ENTRIES_PER_TARGET = 200
# 内置代理预设池（仅存在于代码中，UI/提示/错误文案不得出现具体域名或 URL）
GH_PROXY_PREFIXES = (
    "https://gh-proxy.com/",
    "https://gh-proxy.org/",
    "https://gh.noki.icu/",
)
# GitHub 官方资产主机白名单：任何下载目标（代理前的原始 URL）必须属于此集合
GITHUB_ASSET_HOSTS = frozenset({
    "github.com",
    "objects.githubusercontent.com",
    "release-assets.githubusercontent.com",
    "github-releases.githubusercontent.com",
})
PROBE_RANGE_BYTES = 262144  # Range: bytes=0-262143，用于下载方式测速
GH_PROXY_ERROR = "加速代理请求失败，可重试直连、重新选择下载方式或跳转下载页面"
SHA256_RE = re.compile(r"^sha256:([0-9a-fA-F]{64})$")

# --------------------------------------------------------------------------- #
# 日间 / 夜间皮肤配色
# --------------------------------------------------------------------------- #
THEMES = {
    "dark": {
        "BG": "#121722", "SURFACE": "#1b2232", "SURFACE2": "#222b3d",
        "BORDER": "#2f3b52", "FG": "#e6edf7", "MUTED": "#9aa8bf",
        "ACCENT": "#4da3ff", "GREEN": "#3ddc97", "CYAN": "#56c8e8",
        "ORANGE": "#ffb454", "RED": "#ff6b7a", "WHITE": "#ffffff",
        "ACTIVE_BG": "#263750", "HOVER": "#2a364c", "SEL_BG": "#1d3552",
        "WARN_BG": "#3a2a1e", "WARN_FG": "#ffb454", "SWITCH_OFF": "#3a465c",
        "BTN_ACTIVE_FG": "#081422",
    },
    "light": {
        "BG": "#f2f5fa", "SURFACE": "#ffffff", "SURFACE2": "#e8eef7",
        "BORDER": "#d0daea", "FG": "#1a2436", "MUTED": "#5d6c85",
        "ACCENT": "#2563eb", "GREEN": "#0f9d58", "CYAN": "#0b88a8",
        "ORANGE": "#c2650a", "RED": "#dc2626", "WHITE": "#ffffff",
        "ACTIVE_BG": "#dbeafe", "HOVER": "#e6eefc", "SEL_BG": "#d8e9ff",
        "WARN_BG": "#fff3e0", "WARN_FG": "#b45309", "SWITCH_OFF": "#b8c4d6",
        "BTN_ACTIVE_FG": "#ffffff",
    },
}

IMPACT_META = {
    "safe": ("安全", "GREEN", "纯缓存，程序启动时自动重建，不影响运行"),
    "low": ("低", "CYAN", "日志/崩溃/临时文件，不影响运行，仅丢失排障线索"),
    "medium": ("中", "ORANGE", "更新包或临时会话，不影响核心功能，可能触发重新下载或丢失临时状态"),
    "protected": ("受保护", "RED", "凭据、配置、数据库、运行时或聊天数据，禁止清理"),
}

PRESETS = {
    "all": {"safe", "low", "medium"},
    "safe": {"safe"},
    "safe_low": {"safe", "low"},
    "medium": {"medium"},
    "none": set(),
}

# --------------------------------------------------------------------------- #
# 扫描目标定义（均基于 %USERPROFILE% / %LOCALAPPDATA% / %APPDATA% 展开）
# --------------------------------------------------------------------------- #
TARGETS = [
    {
        "id": "doubao_work",
        "name": "豆包工作",
        "short": "豆包工作",
        "icon": ("豆", "#3b82f6"),
        "processes": ["DoubaoWork.exe", "DoubaoWork"],
        "roots": [
            ("%LOCALAPPDATA%\\DoubaoWork", 5),
            ("%APPDATA%\\DoubaoWork", 3),
        ],
    },
    {
        "id": "workbuddy",
        "name": "WorkBuddy",
        "short": "WorkBuddy",
        "icon": ("W", "#2e9e78"),
        "processes": ["WorkBuddy.exe"],
        "roots": [
            ("%USERPROFILE%\\.workbuddy", 4),
            ("%APPDATA%\\WorkBuddy", 3),
            ("%LOCALAPPDATA%\\@genieworkbuddy-desktop-updater", 3),
        ],
    },
    {
        "id": "workbuddy_ai",
        "name": "WorkBuddy AI",
        "short": "WorkBuddy AI",
        "icon": ("AI", "#8b5cf6"),
        "processes": ["WorkBuddy AI.exe", "WorkBuddy.exe"],
        "roots": [
            ("%USERPROFILE%\\.workbuddy-ai", 4),
            ("%APPDATA%\\WorkBuddy AI", 3),
            ("%USERPROFILE%\\.workbuddy-computer-use", 3),
            ("%USERPROFILE%\\.workbuddy-key-fallback", 2),
        ],
    },
    {
        "id": "doubao",
        "name": "豆包",
        "short": "豆包",
        "icon": ("豆", "#f97316"),
        "processes": ["Doubao.exe"],
        "roots": [
            ("%LOCALAPPDATA%\\Doubao", 5),
            ("%APPDATA%\\Doubao", 3),
            ("%LOCALAPPDATA%\\DoubaoIme", 3),
            ("%LOCALAPPDATA%\\DoubaoLinkRouter", 3),
        ],
    },
    {
        "id": "qianwen",
        "name": "千问",
        "short": "千问",
        "icon": ("问", "#0fa3a3"),
        "processes": ["Qianwen.exe", "QianwenShell.exe"],
        "roots": [
            ("%LOCALAPPDATA%\\Qianwen", 5),
            ("%LOCALAPPDATA%\\QianwenUpdater", 3),
            ("%APPDATA%\\QianwenShell", 3),
        ],
    },
    {
        "id": "deepseek_harness",
        "name": "DeepSeek Harness",
        "short": "DeepSeek",
        "icon": ("深", "#4d6bfe"),
        "processes": ["dsh-desktop.exe", "DshDesktop.exe", "deepseek-harness.exe", "dsh.exe"],
        "roots": [
            ("%APPDATA%\\@deepseek-ai", 5),
            ("%LOCALAPPDATA%\\@deepseek-aidsh-desktop-updater", 3),
            ("%USERPROFILE%\\.dsh", 4),
        ],
    },
    {
        "id": "qwen_office",
        "name": "千问办公（QwenWorkCN）",
        "short": "千问办公",
        "icon": ("办", "#2563eb"),
        "processes": ["QwenWorkCN.exe", "QwenOffice.exe", "qwoffice.exe"],
        "roots": [
            ("%USERPROFILE%\\.qwenworkcn\\app-data\\com.qwenwork.qwoffice", 4),
            ("%APPDATA%\\QwenWorkCN", 4),
            ("%LOCALAPPDATA%\\qwen-work-cn-updater", 3),
            ("%USERPROFILE%\\.qwenworkcn", 5),
        ],
    },
    {
        "id": "quark_kbot",
        "name": "夸克 kbot",
        "short": "夸克kbot",
        "icon": ("夸", "#f59e0b"),
        "processes": ["Quark.exe", "QuarkUpdater.exe", "kbot.exe"],
        "roots": [
            ("%LOCALAPPDATA%\\Quark\\User Data", 5),
            ("%LOCALAPPDATA%\\Quark\\aio_stat_libaem", 3),
            ("%LOCALAPPDATA%\\QuarkUpdater", 3),
            ("%APPDATA%\\Quark", 3),
            ("%APPDATA%\\The Quark Authors", 2),
            ("%APPDATA%\\quark-cloud-drive", 2),
        ],
    },
    {
        "id": "model_tools",
        "name": "模型与编码助手（LobsterAI / Qoder / TRAE / Cline / Loomy / Raccoon / MiniMax Code / ZCode / Gemini）",
        "short": "模型助手",
        "icon": ("模", "#ec4899"),
        "processes": [
            "Qoder-win-x64-user.exe", "Qoder.exe", "Trae.exe", "TraeCN.exe",
            "Cline.exe", "LobsterAI.exe", "Loomy.exe", "Raccoon.exe",
            "MiniMaxCode.exe", "ZCode.exe", "gemini.exe",
        ],
        "roots": [
            # LobsterAI（有道）
            ("%APPDATA%\\LobsterAI", 4),
            ("%LOCALAPPDATA%\\LobsterAI", 4),
            ("%APPDATA%\\NetEase\\LobsterAI", 3),
            ("%USERPROFILE%\\.lobsterai", 3),
            # Qoder / Qoder 中国版
            ("%APPDATA%\\Qoder", 4),
            ("%LOCALAPPDATA%\\Qoder", 4),
            ("%LOCALAPPDATA%\\qoder-updater", 2),
            ("%USERPROFILE%\\.qoder", 3),
            ("%USERPROFILE%\\.qoder-cn", 3),
            # TRAE（字节）
            ("%APPDATA%\\TRAE", 4),
            ("%LOCALAPPDATA%\\TRAE", 4),
            ("%APPDATA%\\TraeCN", 4),
            ("%LOCALAPPDATA%\\TraeCN", 4),
            ("%USERPROFILE%\\.trae", 3),
            ("%USERPROFILE%\\.trae-cn", 3),
            # Cline
            ("%APPDATA%\\Cline", 4),
            ("%LOCALAPPDATA%\\Cline", 3),
            ("%USERPROFILE%\\.cline", 3),
            # Loomy
            ("%APPDATA%\\Loomy", 4),
            ("%LOCALAPPDATA%\\Loomy", 3),
            ("%USERPROFILE%\\.loomy", 3),
            # Raccoon
            ("%APPDATA%\\Raccoon", 4),
            ("%LOCALAPPDATA%\\Raccoon", 3),
            ("%USERPROFILE%\\.raccoon", 3),
            # MiniMax Code / 国际版
            ("%APPDATA%\\MiniMax", 4),
            ("%APPDATA%\\MiniMaxCode", 4),
            ("%LOCALAPPDATA%\\MiniMax", 3),
            ("%USERPROFILE%\\.minimax", 3),
            ("%USERPROFILE%\\.minimax-code", 3),
            # ZCode（智谱）
            ("%APPDATA%\\ZCode", 4),
            ("%LOCALAPPDATA%\\ZCode", 3),
            ("%APPDATA%\\ZhipuAI", 3),
            ("%USERPROFILE%\\.zcode", 3),
            # Gemini / Google Code Assist
            ("%APPDATA%\\Google\\Gemini", 3),
            ("%LOCALAPPDATA%\\Google\\GeminiCLI", 4),
            ("%LOCALAPPDATA%\\gemini-cli", 3),
            ("%USERPROFILE%\\.gemini", 3),
            ("%USERPROFILE%\\.google\\gemini", 3),
        ],
    },
    {
        "id": "agents",
        "name": "其他智能体（通用目录）",
        "short": "其他智能体",
        "icon": ("✦", "#637da6"),
        "processes": [],
        "roots": [
            ("%USERPROFILE%\\.cache", 2),
            ("%USERPROFILE%\\.codebuddy", 3),
            ("%USERPROFILE%\\.agents", 3),
            ("%USERPROFILE%\\.quark-agent", 3),
            ("%USERPROFILE%\\.copilot", 3),
            ("%LOCALAPPDATA%\\CodeBuddyExtension", 3),
            ("%USERPROFILE%\\.xparse-cli", 2),
            ("%USERPROFILE%\\.lark-cli", 2),
            ("%USERPROFILE%\\.sheetagent", 2),
            ("%USERPROFILE%\\.our-free-model", 2),
        ],
    },
    {
        "id": "artifacts",
        "name": "智能体产物目录",
        "short": "智能体产物",
        "icon": ("产", "#e11d48"),
        "processes": [],
        "roots": [
            ("%USERPROFILE%\\.workbuddy-ai\\workspace", 4),
            ("%USERPROFILE%\\.workbuddy\\workspace", 4),
            ("%USERPROFILE%\\.workbuddy-ai\\artifact-index", 2),
            ("%USERPROFILE%\\.workbuddy\\artifact-index", 2),
            ("%USERPROFILE%\\.workbuddy-ai\\app\\attachment-staging", 2),
            ("%USERPROFILE%\\.workbuddy\\app\\attachment-staging", 2),
            ("%USERPROFILE%\\.qwenworkcn\\workspace", 3),
            ("%USERPROFILE%\\.qwenworkcn\\shell-outputs", 2),
            ("%APPDATA%\\QwenWorkCN\\agent-runtime", 3),
            ("%LOCALAPPDATA%\\DoubaoWork\\User Data\\Default\\.doubaowork\\agent_mode\\workspace", 3),
            ("%LOCALAPPDATA%\\Doubao\\User Data\\Default\\.doubao\\agent_mode\\workspace", 3),
        ],
    },
]

# 绝对不可删除的根路径（展开后精确匹配）
NEVER_DELETE_EXACT = [
    "%USERPROFILE%\\.workbuddy-ai",
    "%USERPROFILE%\\.workbuddy",
    "%USERPROFILE%\\.qwenworkcn",
    "%LOCALAPPDATA%\\DoubaoWork",
    "%LOCALAPPDATA%\\DoubaoWork\\User Data",
    "%LOCALAPPDATA%\\Doubao",
    "%LOCALAPPDATA%\\Doubao\\User Data",
    "%LOCALAPPDATA%\\Qianwen",
    "%LOCALAPPDATA%\\Qianwen\\User Data",
    "%APPDATA%\\QwenWorkCN",
    "%USERPROFILE%\\.cache",
    # 更新程序根目录：禁止整体删除，仅展开清理内部下载缓存
    "%LOCALAPPDATA%\\@genieworkbuddy-desktop-updater",
    "%LOCALAPPDATA%\\QianwenUpdater",
    "%LOCALAPPDATA%\\qoder-updater",
    # 新目标根目录：禁止整体删除
    "%APPDATA%\\@deepseek-ai",
    "%USERPROFILE%\\.dsh",
    "%LOCALAPPDATA%\\@deepseek-aidsh-desktop-updater",
    "%USERPROFILE%\\.qwenworkcn\\app-data",
    "%LOCALAPPDATA%\\qwen-work-cn-updater",
    "%LOCALAPPDATA%\\Quark",
    "%LOCALAPPDATA%\\Quark\\User Data",
    "%LOCALAPPDATA%\\QuarkUpdater",
    "%APPDATA%\\Quark",
    "%APPDATA%\\The Quark Authors",
    "%APPDATA%\\quark-cloud-drive",
    # v2.7 模型与编码助手根目录：禁止整体删除
    "%APPDATA%\\LobsterAI",
    "%LOCALAPPDATA%\\LobsterAI",
    "%APPDATA%\\NetEase\\LobsterAI",
    "%USERPROFILE%\\.lobsterai",
    "%APPDATA%\\Qoder",
    "%LOCALAPPDATA%\\Qoder",
    "%USERPROFILE%\\.qoder",
    "%USERPROFILE%\\.qoder-cn",
    "%APPDATA%\\TRAE",
    "%LOCALAPPDATA%\\TRAE",
    "%APPDATA%\\TraeCN",
    "%LOCALAPPDATA%\\TraeCN",
    "%USERPROFILE%\\.trae",
    "%USERPROFILE%\\.trae-cn",
    "%APPDATA%\\Cline",
    "%LOCALAPPDATA%\\Cline",
    "%USERPROFILE%\\.cline",
    "%APPDATA%\\Loomy",
    "%LOCALAPPDATA%\\Loomy",
    "%USERPROFILE%\\.loomy",
    "%APPDATA%\\Raccoon",
    "%LOCALAPPDATA%\\Raccoon",
    "%USERPROFILE%\\.raccoon",
    "%APPDATA%\\MiniMax",
    "%APPDATA%\\MiniMaxCode",
    "%LOCALAPPDATA%\\MiniMax",
    "%USERPROFILE%\\.minimax",
    "%USERPROFILE%\\.minimax-code",
    "%APPDATA%\\ZCode",
    "%LOCALAPPDATA%\\ZCode",
    "%APPDATA%\\ZhipuAI",
    "%USERPROFILE%\\.zcode",
    "%APPDATA%\\Google\\Gemini",
    "%LOCALAPPDATA%\\Google\\GeminiCLI",
    "%LOCALAPPDATA%\\gemini-cli",
    "%USERPROFILE%\\.gemini",
    "%USERPROFILE%\\.google\\gemini",
    "%USERPROFILE%",

    "%USERPROFILE%\\Desktop",
    "%USERPROFILE%\\Documents",
    "%USERPROFILE%\\Downloads",
    "C:\\",
]

# 名称精确匹配 -> (类别, 影响等级, 说明)
PROTECTED_NAMES = {
    # 凭据 / 登录态
    "login data": ("凭据与登录态", "protected", "保存账号登录凭据，删除会导致登出"),
    "login data for account": ("凭据与登录态", "protected", "保存账号登录凭据，删除会导致登出"),
    "cookies": ("凭据与登录态", "protected", "登录会话 Cookie，删除会导致重新登录"),
    "extension cookies": ("凭据与登录态", "protected", "扩展登录态 Cookie"),
    "auth": ("凭据与登录态", "protected", "身份认证数据"),
    "auth-v2.dat": ("凭据与登录态", "protected", "身份认证数据"),
    "auth.dat": ("凭据与登录态", "protected", "身份认证数据"),
    "keyblob": ("凭据与登录态", "protected", "本地密钥容器，删除会导致凭据失效"),
    "security": ("凭据与登录态", "protected", "安全与加密配置"),
    "engine-maas-key.dat": ("凭据与登录态", "protected", "模型服务密钥文件"),
    "clientcertificates": ("凭据与登录态", "protected", "客户端证书"),
    "local state": ("配置与设置", "protected", "应用全局配置与加密密钥，删除会破坏启动与登录态"),
    "preferences": ("配置与设置", "protected", "浏览器/应用配置"),
    "secure preferences": ("配置与设置", "protected", "受保护配置项"),
    "settings.json": ("配置与设置", "protected", "核心配置文件"),
    "gpu-config.json": ("配置与设置", "protected", "GPU 运行配置"),
    "gray-config": ("配置与设置", "protected", "灰度与版本配置"),
    "versions.json": ("配置与设置", "protected", "版本信息"),
    "last-launch.json": ("配置与设置", "protected", "启动状态"),
    "startup-seed-version.json": ("配置与设置", "protected", "启动版本种子"),
    "device-id": ("设备标识", "protected", "设备身份标识，删除可能导致授权异常"),
    "device-id.machine": ("设备标识", "protected", "设备身份标识"),
    "installation_id": ("设备标识", "protected", "安装标识"),
    "machine-id": ("设备标识", "protected", "设备标识"),
    "login-device-nonce": ("设备标识", "protected", "登录设备校验信息"),
    "epoch-marker-12780.json": ("设备标识", "protected", "启动校验标记"),
    # 数据库 / 历史
    "workbuddy.db": ("本地数据库", "protected", "核心业务数据库，包含任务与历史记录"),
    "workbuddy.db-wal": ("本地数据库", "protected", "数据库预写日志，属于数据库本体"),
    "workbuddy.db-shm": ("本地数据库", "protected", "数据库共享内存索引，属于数据库本体"),
    "edge-sync-mapping-v4.db": ("本地数据库", "protected", "同步映射数据库"),
    "edge-sync-mapping-v4.db-shm": ("本地数据库", "protected", "同步映射数据库附属文件"),
    "edge-sync-mapping-v4.db-wal": ("本地数据库", "protected", "同步映射数据库附属文件"),
    "host-agent-responses.db": ("本地数据库", "protected", "智能体响应记录数据库"),
    "history": ("历史与书签", "protected", "浏览与访问历史"),
    "history-journal": ("历史与书签", "protected", "历史数据库日志"),
    "bookmarks": ("历史与书签", "protected", "收藏夹"),
    "bookmarks.bak": ("历史与书签", "protected", "收藏夹备份"),
    "legacybookmarks": ("历史与书签", "protected", "旧版收藏夹"),
    "favicons": ("历史与书签", "protected", "站点图标数据库"),
    "favicons-journal": ("历史与书签", "protected", "站点图标数据库日志"),
    "account web data": ("历史与书签", "protected", "账户网页数据"),
    "account web data-journal": ("历史与书签", "protected", "账户网页数据日志"),
    "affiliation database": ("历史与书签", "protected", "站点关联数据"),
    "affiliation database-journal": ("历史与书签", "protected", "站点关联数据日志"),
    "cms_store": ("历史与书签", "protected", "应用内容存储"),
    "cms_data": ("历史与书签", "protected", "应用内容数据"),
    "local storage": ("聊天与会话数据", "protected", "本地持久化业务数据，可能含登录态与聊天记录"),
    "indexeddb": ("聊天与会话数据", "protected", "结构化业务数据，可能含聊天记录与设置"),
    "webstorage": ("聊天与会话数据", "protected", "网页业务存储"),
    "sharedstorage": ("聊天与会话数据", "protected", "共享业务存储"),
    "network": ("凭据与登录态", "protected", "网络目录内含 Cookie 与凭据，整体保护"),
    "doubaostorage": ("聊天与会话数据", "protected", "豆包业务数据"),
    "chats": ("聊天与会话数据", "protected", "聊天记录目录"),
    "sessions": ("聊天与会话数据", "protected", "会话记录目录"),
    "projects": ("聊天与项目数据", "protected", "用户项目与工作区数据"),
    "workspace": ("聊天与项目数据", "protected", "用户工作区数据"),
    "memory": ("聊天与项目数据", "protected", "长期记忆与项目笔记"),
    "skills": ("聊天与项目数据", "protected", "已安装技能"),
    "plugins": ("聊天与项目数据", "protected", "已安装插件"),
    "connectors": ("聊天与项目数据", "protected", "连接器配置"),
    "extensions": ("聊天与项目数据", "protected", "已安装扩展"),
    "identity-data": ("聊天与项目数据", "protected", "身份数据"),
    "identity-isolation.flag": ("聊天与项目数据", "protected", "身份隔离标记"),
    "user data": ("配置与数据容器", "protected", "应用数据容器，禁止整体清理；请展开勾选内部具体缓存项"),
    "default": ("配置与数据容器", "protected", "默认用户配置容器，禁止整体清理；请展开勾选内部具体缓存项"),
    "app-data": ("聊天与项目数据", "protected", "应用业务数据"),
    "data": ("聊天与项目数据", "protected", "应用业务数据"),
    "v2": ("聊天与项目数据", "protected", "业务数据目录"),
    "qcr": ("聊天与项目数据", "protected", "业务数据目录"),
    "qcr-host": ("聊天与项目数据", "protected", "业务数据目录"),
    "qwapps-state": ("聊天与项目数据", "protected", "应用状态数据"),
    "qwapps-installation": ("聊天与项目数据", "protected", "应用安装状态"),
    "user-display": ("配置与设置", "protected", "用户显示配置"),
    "assistant-display": ("配置与设置", "protected", "助手显示配置"),
    "in-app-browser-tabs.json": ("聊天与会话数据", "protected", "内置浏览器标签页状态"),
    "session-drafts.json": ("聊天与会话数据", "protected", "会话草稿"),
    # 运行时依赖
    "binaries": ("运行时依赖", "protected", "内置 Python/运行时二进制，删除会导致程序无法启动"),
    "native-runtimes": ("运行时依赖", "protected", "原生运行时依赖"),
    "runtime": ("运行时依赖", "protected", "运行时依赖"),
    "aap-runtime": ("运行时依赖", "protected", "应用运行时"),
    "sandbox-runtime": ("运行时依赖", "protected", "沙箱运行时"),
    "sandbox_runtime": ("运行时依赖", "protected", "沙箱运行时与基础环境，删除会影响程序功能"),
    "local-inference": ("运行时依赖", "protected", "本地推理组件与模型"),
    "engine-maas-key": ("运行时依赖", "protected", "推理引擎数据"),
    "application": ("程序安装文件", "protected", "应用主程序目录"),
    "bulitinextensions": ("程序安装文件", "protected", "内置扩展，随程序安装"),
    "ondeviceheadsuggestmodel": ("程序安装文件", "protected", "内置本地模型"),
    "widevinecd m": ("程序安装文件", "protected", "内置组件"),
    "widevinecdm": ("程序安装文件", "protected", "内置组件"),
    "meipreload": ("程序安装文件", "protected", "内置预加载组件"),
    # 深度分析后确认需保护的运行时与业务数据
    "sandbox_envs_dir": ("沙箱运行环境", "protected", "沙箱隔离环境与用户主目录，禁止整体清理；可勾选内部 .cache / .env_caches / .tmp"),
    "connector_runtime": ("运行时依赖", "protected", "连接器可执行程序与依赖包，禁止整体清理；可勾选内部 .staging 暂存目录"),
    "saman_shell_db_storage": ("本地数据库", "protected", "应用持久化数据库，禁止清理"),
    "saman_shell_persistent_storage_v1": ("业务数据存储", "protected", "应用持久化业务存储，禁止清理"),
    "local extension settings": ("扩展数据", "protected", "扩展持久化设置与状态"),
    "common.db": ("本地数据库", "protected", "通用业务数据库"),
    "common.db-shm": ("本地数据库", "protected", "通用业务数据库附属文件"),
    "common.db-wal": ("本地数据库", "protected", "通用业务数据库预写日志"),
    "cookie_store.db": ("凭据与登录态", "protected", "Cookie 存储数据库"),
    "cookie_store.db-shm": ("凭据与登录态", "protected", "Cookie 存储数据库附属文件"),
    "cookie_store.db-wal": ("凭据与登录态", "protected", "Cookie 存储数据库预写日志"),
    "im.db": ("本地数据库", "protected", "消息数据库"),
    "im.db-shm": ("本地数据库", "protected", "消息数据库附属文件"),
    "im.db-wal": ("本地数据库", "protected", "消息数据库预写日志"),
    "qwenwork.db": ("本地数据库", "protected", "千问任务与会话数据库"),
    "qwenwork.db-shm": ("本地数据库", "protected", "千问数据库附属文件"),
    "qwenwork.db-wal": ("本地数据库", "protected", "千问数据库预写日志"),
    "app": ("程序安装目录", "protected", "应用主程序目录，禁止整体清理；请勾选内部缓存"),
    "session": ("会话配置容器", "protected", "内置浏览器会话配置容器，含 Local State/Preferences，禁止整体清理"),
    "qxc": ("运行时容器", "protected", "千问运行时容器，禁止整体清理；可勾选内部下载缓存"),
    "qwapps": ("应用安装目录", "protected", "已安装应用包与清单，禁止整体清理"),
    "bin": ("运行时依赖", "protected", "内置命令行与运行时二进制，禁止清理"),
    "ext": ("运行时依赖", "protected", "扩展二进制依赖，禁止清理"),
    "node_modules": ("运行时依赖", "protected", "Node.js 依赖包，删除会导致连接器无法运行"),
    "venv": ("运行时依赖", "protected", "Python 虚拟环境，删除会导致相关功能无法运行"),
    "ima-file-viewer": ("内置组件", "protected", "文件预览组件与版本化程序，禁止清理"),
    "appearance-resources": ("主题资源", "protected", "当前主题皮肤资源，删除可能导致界面样式丢失"),
    "remote": ("内置组件", "protected", "远程控制组件程序文件"),
    "remote-package": ("内置组件", "protected", "远程控制组件程序包"),
    "external-packages": ("内置组件", "protected", "外部命令行工具程序包"),
    "blobs": ("业务数据存储", "protected", "内容寻址业务数据块，用途未知，默认保护"),
    "pars_data": ("业务数据存储", "protected", "文档解析结果数据，非缓存，默认保护"),
    "sdk_storage": ("业务数据库", "protected", "含登录 Cookie 与消息数据库，禁止清理"),
    # 智能体产物目录中的核心数据与索引
    ".modify_backup_meta": ("产物快照元数据", "protected", "文件修改快照索引，禁止单独清理以免破坏回滚索引"),
    "gc_config.json": ("产物索引配置", "protected", "产物清理策略配置"),
    "artifact_receipts": ("产物记录", "protected", "产物交付凭据与记录，禁止清理"),
    "native-product-artifacts-builtin": ("内置产物资源", "protected", "内置产物资源，随程序生成"),
    ".sessions": ("会话记录", "protected", "智能体会话记录，禁止清理"),
    "conversation": ("对话记录", "protected", "智能体对话历史，禁止清理"),
    "experience": ("智能体经验数据", "protected", "智能体长期经验数据，禁止清理"),
    ".skills": ("已安装技能", "protected", "智能体技能目录，禁止清理"),
    ".user_skills": ("用户技能", "protected", "用户自定义技能，禁止清理"),
    # v2.6 DeepSeek Harness / 千问办公 / 夸克 kbot 核心容器
    "@deepseek-ai": ("DeepSeek 应用容器", "protected", "DeepSeek Harness 应用数据容器，禁止整体清理；请勾选内部缓存"),
    "dsh-desktop": ("DeepSeek 桌面配置", "protected", "DeepSeek Harness 桌面配置与运行时容器，禁止整体清理；请展开勾选内部缓存"),
    "our-free-model": ("模型运行目录", "protected", "本地模型运行数据，禁止清理"),
    "com.qwenwork.qwoffice": ("千问办公应用数据", "protected", "千问办公应用业务数据，禁止整体清理；请展开勾选内部缓存"),
    "the quark authors": ("夸克程序容器", "protected", "夸克程序数据容器，禁止整体清理"),
    "quark-cloud-drive": ("夸克网盘数据", "protected", "夸克网盘业务数据，禁止整体清理；可勾选内部日志"),
    "quark": ("夸克应用容器", "protected", "夸克应用数据容器，禁止整体清理；请展开勾选内部缓存"),
    "aio_stat_libaem": ("夸克统计容器", "protected", "夸克统计容器，禁止整体清理；可勾选内部日志目录"),
    "partitions": ("隔离分区容器", "protected", "隔离分区可能含登录态与本地存储，禁止整体清理；请展开勾选内部具体缓存"),
    "quarkupdater": ("夸克更新程序", "protected", "夸克更新程序多版本目录，禁止整体清理；可勾选内部 Update 下载缓存与 Crashpad"),
    # v2.7 模型与编码助手核心容器
    "lobsterai": ("LobsterAI 应用容器", "protected", "LobsterAI 应用数据容器，禁止整体清理；请展开勾选内部缓存"),
    "qoder": ("Qoder 应用容器", "protected", "Qoder 应用数据容器，禁止整体清理；请展开勾选内部缓存"),
    "qoder-cn": ("Qoder 中国版入口", "protected", "Qoder 中国版启动入口与配置，禁止清理"),
    "trae": ("TRAE 应用容器", "protected", "TRAE 应用数据容器，禁止整体清理；请展开勾选内部缓存"),
    "traecn": ("TRAE 中国版容器", "protected", "TRAE 中国版应用数据容器，禁止整体清理"),
    "cline": ("Cline 应用容器", "protected", "Cline 配置与对话数据容器，禁止整体清理；请展开勾选内部缓存"),
    "loomy": ("Loomy 应用容器", "protected", "Loomy 应用数据容器，禁止整体清理"),
    "raccoon": ("Raccoon 应用容器", "protected", "Raccoon 应用数据容器，禁止整体清理"),
    "minimax": ("MiniMax 应用容器", "protected", "MiniMax 应用数据容器，禁止整体清理"),
    "minimaxcode": ("MiniMax Code 容器", "protected", "MiniMax Code 配置与会话数据，禁止整体清理"),
    "zcode": ("ZCode 应用容器", "protected", "ZCode 应用数据容器，禁止整体清理"),
    "zhipuai": ("智谱应用容器", "protected", "智谱应用数据容器，禁止整体清理"),
    "gemini": ("Gemini 应用容器", "protected", "Gemini / Google Code Assist 配置与会话数据，禁止整体清理"),
    "gemini-cli": ("Gemini CLI 容器", "protected", "Gemini CLI 配置与历史，禁止整体清理；请展开勾选内部缓存"),
    "models": ("本地模型目录", "protected", "模型权重或本地模型文件，删除会破坏功能且难以恢复，禁止清理"),
    "model_cache": ("模型缓存", "protected", "本地模型与权重缓存，删除可能导致重新下载大量文件，默认保护"),
    "checkpoints": ("模型检查点", "protected", "模型检查点文件，默认保护"),
    # 剪贴板图片容器（仅允许按文件名正则勾选内部时间戳图片）
    "clipboard-images": ("临时剪贴板图片容器", "protected", "剪贴板图片目录，禁止整体清理；仅可勾选内部时间戳图片缓存"),
    # 连接器市场容器（内部 icons 为已白名单图标资源缓存，仅补扫内部白名单子项）
    "connectors-marketplace": ("连接器市场容器", "protected", "连接器市场数据目录，禁止整体清理；仅可勾选内部图标资源缓存"),
}

# 名称精确匹配 -> (类别, 影响等级, 说明)
CACHE_NAMES = {
    "cache": ("浏览器/应用缓存", "safe", "网页与接口缓存，程序会自动重建"),
    "cache_data": ("浏览器/应用缓存", "safe", "Chromium 磁盘缓存，程序会自动重建"),
    "cache_storage": ("浏览器/应用缓存", "safe", "浏览器存储缓存，程序会自动重建"),
    "code cache": ("浏览器/应用缓存", "safe", "JS/Wasm 编译缓存，程序会自动重建"),
    "gpucache": ("GPU/着色器缓存", "safe", "GPU 指令缓存，程序会自动重建"),
    "grshadercache": ("GPU/着色器缓存", "safe", "图形着色器缓存，程序会自动重建"),
    "graphitedawncache": ("GPU/着色器缓存", "safe", "Dawn 图形缓存，程序会自动重建"),
    "dawngraphitecache": ("GPU/着色器缓存", "safe", "Dawn 图形缓存，程序会自动重建"),
    "dawnwebgpucache": ("GPU/着色器缓存", "safe", "WebGPU 着色器缓存，程序会自动重建"),
    "shadercache": ("GPU/着色器缓存", "safe", "着色器缓存，程序会自动重建"),
    "d3dscache": ("GPU/着色器缓存", "safe", "Direct3D 着色器缓存，程序会自动重建"),
    "shared dictionary": ("浏览器/应用缓存", "safe", "压缩字典缓存，程序会自动重建"),
    "component_crx_cache": ("浏览器/应用缓存", "safe", "内置组件缓存，程序会自动重建"),
    "autofillaimodalcache": ("浏览器/应用缓存", "safe", "本地模型辅助缓存，程序会自动重建"),
    "editor-sdk-static-cache": ("编辑器缓存", "safe", "编辑器静态资源缓存，程序会自动重建"),
    "optimizationhints": ("浏览器/应用缓存", "safe", "预加载优化提示缓存"),
    "origintrials": ("浏览器/应用缓存", "safe", "Origin Trials 元数据缓存"),
    "persistentorigintrials": ("浏览器/应用缓存", "safe", "Origin Trials 元数据缓存"),
    "certificaterevocation": ("网络校验缓存", "safe", "证书吊销列表缓存，会自动更新"),
    "pkimetadata": ("网络校验缓存", "safe", "PKI 元数据缓存，会自动更新"),
    "crowd deny": ("网络校验缓存", "safe", "安全名单数据缓存"),
    "safe browsing": ("网络校验缓存", "safe", "安全浏览数据缓存"),
    "subresource filter": ("网络校验缓存", "safe", "资源过滤规则缓存"),
    "safetytips": ("网络校验缓存", "safe", "安全提示缓存"),
    "trusttokenkeycommitments": ("网络校验缓存", "safe", "信任令牌元数据缓存"),
    "filetypepolicies": ("网络校验缓存", "safe", "文件类型策略缓存"),
    "amountextractionheuristicregexes": ("网络校验缓存", "safe", "内置规则缓存"),
    "captchaproviders": ("网络校验缓存", "safe", "验证码提供方元数据缓存"),
    "firstpartysets preloaded": ("网络校验缓存", "safe", "预加载元数据缓存"),
    "firstpartysets": ("网络校验缓存", "safe", "预加载元数据缓存"),
    "privacysandboxattestationspreloaded": ("网络校验缓存", "safe", "隐私沙盒元数据缓存"),
    "sslerrorassistant": ("网络校验缓存", "safe", "SSL 错误助手缓存"),
    "zxcvbnData".lower(): ("网络校验缓存", "safe", "密码强度词典缓存"),
    "dictionaries": ("网络校验缓存", "safe", "拼写词典缓存"),
    "interestgroups": ("浏览器/应用缓存", "safe", "广告/兴趣分组缓存"),
    "privateaggregation": ("浏览器/应用缓存", "safe", "聚合统计缓存"),
    "__pycache__": ("Python 缓存", "safe", "Python 字节码缓存，会自动重新生成"),
    "editor-sdk-backup": ("编辑器缓存", "safe", "编辑器 SDK 备份缓存"),
    # v2.1 深度分析新增
    "codecache": ("浏览器/应用缓存", "safe", "内置应用编译缓存，程序会自动重建"),
    ".env_caches": ("沙箱环境缓存", "safe", "沙箱环境依赖缓存，按需自动重建；不影响程序运行"),
    "playbook-covers": ("封面缩略图缓存", "safe", "封面图片缓存，会自动重新下载；不影响运行"),
    "xdg-cache": ("CLI 缓存", "safe", "命令行工具缓存，会自动重建；不影响运行"),
    "icons": ("图标资源缓存", "safe", "连接器图标资源缓存，会自动重新获取"),
    # v2.6 DeepSeek Harness / 千问办公 / 夸克 kbot 缓存
    "gpupersistentcache": ("GPU/着色器缓存", "safe", "DeepSeek Harness 持久化 GPU 缓存，程序会自动重建"),
    "dns-cache": ("网络校验缓存", "safe", "DNS 解析缓存，会自动更新"),
    "cache_subtitle": ("封面与字幕缓存", "safe", "夸克字幕缓存，会自动重新获取"),
    "play_list_thumbnail": ("封面缩略图缓存", "safe", "播放列表缩略图缓存，会自动重新生成"),
    "pdfblockcache": ("PDF 渲染缓存", "safe", "PDF 渲染块缓存，会自动重建"),
    "pdf-cache": ("PDF 渲染缓存", "safe", "PDF 视图缓存，会自动重建"),
    "cached_image_fetcher_images": ("图片缓存", "safe", "图片抓取缓存，会自动重建"),
    "image_data_storage": ("图片缓存", "safe", "图片数据缓存，会自动重建"),
    "image_cache": ("图片缓存", "safe", "图片资源缓存，会自动重建"),
    "scriptcache": ("离线资源缓存", "safe", "Service Worker 脚本缓存，会自动重建"),
    "cache_idx": ("缓存索引", "safe", "下载缓存索引，会自动重建"),
    "extensions_crx_cache": ("浏览器/应用缓存", "safe", "扩展包缓存，会自动重建"),
    "optimization_guide_hint_cache_store": ("浏览器/应用缓存", "safe", "优化提示缓存，会自动重建"),
    "resource_cache": ("图片与资源缓存", "safe", "图片与静态资源缓存，会自动重建"),
    # v2.7 模型与编码助手缓存
    "prompt-cache": ("模型提示缓存", "safe", "模型提示词/补全缓存，会自动重建，不影响程序运行"),
    "completion-cache": ("模型补全缓存", "safe", "代码补全缓存，会自动重建，不影响程序运行"),
    "tool-cache": ("工具调用缓存", "safe", "工具调用结果缓存，会自动重建，不影响程序运行"),
    "llm-cache": ("模型响应缓存", "safe", "模型响应临时缓存，会自动重建，不影响程序运行"),
    "cli-cache": ("CLI 缓存", "safe", "命令行助手缓存，会自动重建，不影响运行"),
    "editor-cache": ("编辑器缓存", "safe", "编辑器界面与索引缓存，会自动重建"),
    "asset-cache": ("静态资源缓存", "safe", "静态资源缓存，会自动重新下载"),
    "file-cache": ("文件读取缓存", "safe", "文件读取临时缓存，会自动重建"),
    "webview-cache": ("内置网页缓存", "safe", "内置 WebView 缓存，会自动重建"),
    "cache-v2": ("应用缓存", "safe", "应用磁盘缓存，会自动重建"),
    "wasm-cache": ("Wasm 编译缓存", "safe", "Wasm 编译缓存，会自动重建"),
}

LOG_NAMES = {
    "logs": ("日志与诊断", "low", "运行日志，不影响程序功能，清理后仅无法回看历史排障信息"),
    "log": ("日志与诊断", "low", "运行日志，不影响程序功能"),
    "local traces": ("日志与诊断", "low", "本地追踪日志，不影响运行"),
    "browsermetrics": ("日志与诊断", "low", "性能与崩溃指标采集文件，不影响运行"),
    "crashpad": ("崩溃转储", "low", "崩溃报告与转储，不影响运行，仅丢失崩溃排障材料"),
    "crashdumps": ("崩溃转储", "low", "崩溃转储文件，不影响运行"),
    "diagnostics": ("日志与诊断", "low", "诊断输出，不影响运行"),
    "pending-telemetry": ("日志与诊断", "low", "待上报遥测数据，不影响运行"),
    "usage-log.json": ("日志与诊断", "low", "用量统计日志，不影响运行"),
    "audit-log": ("日志与诊断", "low", "审计日志，不影响运行"),
    "shell-outputs": ("临时文件", "low", "命令输出临时文件，可能影响回看历史命令输出，不影响程序运行"),
    "knowledge-upload-tmp": ("临时文件", "low", "知识库上传临时文件，不影响运行"),
    "tmp": ("临时文件", "low", "临时目录，不影响程序运行"),
    "temp": ("临时文件", "low", "临时目录，不影响程序运行"),
    "aha-ipc-files": ("临时文件", "low", "进程间通信临时文件，退出程序后可清理"),
    # v2.1 深度分析新增
    "traces": ("日志与诊断", "low", "按进程号存放的追踪日志，不影响程序运行，仅丢失排障线索"),
    "tool-output": ("临时文件", "low", "命令行工具输出临时记录，不影响程序运行"),
    "unet": ("日志与诊断", "low", "本地事件与网络诊断记录（LevelDB 埋点），不影响程序运行"),
    "repair": ("修复与诊断缓存", "low", "修复工具缓存与诊断报告（含 cache/report），不影响程序运行"),
    # v2.6 新增日志与临时
    "aio_logger": ("日志与诊断", "low", "夸克统一日志目录，不影响程序运行"),
    "aio_stat": ("日志与诊断", "low", "夸克统计埋点日志，不影响程序运行"),
    "ulog": ("日志与诊断", "low", "夸克用户行为日志，不影响程序运行"),
    "efsreports": ("日志与诊断", "low", "夸克错误报告缓存，不影响程序运行"),
    "agent-trace": ("日志与诊断", "low", "千问办公智能体调用追踪日志，不影响程序运行"),
    "crash-upload": ("崩溃转储", "low", "千问办公崩溃上传队列，不影响程序运行"),
    "fatal-artifacts": ("崩溃转储", "low", "千问办公致命错误转储，不影响程序运行"),
    "migration-telemetry": ("日志与诊断", "low", "迁移遥测日志，不影响程序运行"),
    # v2.7 模型与编码助手日志
    "agent-logs": ("日志与诊断", "low", "模型助手运行日志，不影响程序运行"),
    "cli-logs": ("日志与诊断", "low", "命令行助手日志，不影响程序运行"),
    "lsp-logs": ("日志与诊断", "low", "语言服务日志，不影响程序运行"),
    "mcp-logs": ("日志与诊断", "low", "MCP 工具调用日志，不影响程序运行"),
    "debug-logs": ("日志与诊断", "low", "调试日志，不影响程序运行"),
    "crash-reports": ("崩溃转储", "low", "崩溃报告缓存，不影响程序运行"),
    "sentry": ("崩溃转储", "low", "错误上报缓存，不影响程序运行"),
    "shell-outputs-v2": ("临时文件", "low", "命令输出临时文件，不影响程序运行"),
}

DB_SUFFIXES = (".db", ".db-shm", ".db-wal", ".sqlite", ".sqlite3", ".ldb")
LOG_SUFFIXES = (".log", ".pma", ".dmp", ".old", ".tmp", ".etl", ".trace")
LOG_EXACT_FILES = {"log", "log.old", "browser metrics-spare.pma", "crashpadmetrics-active.pma",
                   "crashpadmetrics.pma"}

UPDATE_NAMES = {
    "update": ("更新与安装缓存", "medium", "应用更新包下载缓存，不影响程序运行，清理后可能需要重新下载更新包"),
    "update_download": ("更新与安装缓存", "medium", "应用更新包下载缓存，不影响程序运行，清理后可能需要重新下载"),
    "qianwenupdater": ("更新与安装缓存", "medium", "千问更新程序缓存，清理后下次更新会重新下载"),
    "installer": ("更新与安装缓存", "medium", "安装包缓存，清理后可能需要重新下载安装包"),
    "doctor_update": ("更新与安装缓存", "medium", "更新组件缓存"),
    "qwapps-staging": ("更新与安装缓存", "medium", "应用暂存区，清理可能导致待安装更新重新下载"),
    "staging": ("更新与安装缓存", "medium", "暂存目录，清理可能触发重新下载"),
    "package cache": ("更新与安装缓存", "medium", "安装包缓存"),
    "updatedownloads": ("更新与安装缓存", "medium", "更新下载包"),
    "pulseupdatedownloads": ("更新与安装缓存", "medium", "更新下载包"),
    "versions": ("更新与安装缓存", "medium", "多版本安装缓存，清理可能删除旧版本回退能力"),
    # v2.1 深度分析新增
    "hot_fix": ("热修复资源缓存", "medium", "历史版本热修复前端资源包，不影响核心运行；清理后可能需重新下载，建议退出程序后清理"),
    ".prepared_packages": ("沙箱预置包缓存", "medium", "沙箱预置依赖包缓存，不影响核心运行；清理后可能重新解压/下载，建议退出程序后清理"),
    ".preparing": ("临时准备区", "medium", "沙箱环境准备中的临时文件，可能影响尚未完成的环境初始化，不影响程序运行"),
    ".staging": ("临时暂存区", "medium", "连接器临时暂存目录，不影响核心运行"),
    ".artifact_staging": ("临时暂存区", "medium", "连接器产物暂存目录，不影响核心运行"),
    "downloads": ("下载安装包缓存", "medium", "下载的工具/安装包缓存，需要时会自动重新下载，不影响程序运行"),
    "legacy": ("旧版市场缓存", "medium", "旧版连接器市场缓存，可能影响离线安装回退，不影响程序运行"),
    "service worker": ("离线资源缓存", "medium", "Service Worker 离线脚本缓存，会自动重新下载，不影响程序运行"),
    # v2.6 新增更新包与可重新下载的资源
    "pending": ("更新与安装缓存", "medium", "DeepSeek Harness 待安装更新包，不影响程序运行；清理后下次更新会重新下载"),
    "updates": ("更新与安装缓存", "medium", "夸克更新包缓存，不影响程序运行；清理后可能需要重新下载"),
    "office-cdn-candidates": ("更新与安装缓存", "medium", "千问办公 CDN 候选安装包缓存，不影响程序运行"),
    "task-package-download": ("更新与安装缓存", "medium", "迁移任务包下载缓存，不影响程序运行，需要时会重新下载"),
    "task-package-staging": ("更新与安装缓存", "medium", "迁移任务包暂存区，不影响程序运行"),
    "remote_resource_cache": ("可重下资源缓存", "medium", "夸克下载的图像/嵌入模型等远程资源缓存，不影响核心功能；清理后按需重新下载"),
    "quarkacceleratorupgrade": ("更新与安装缓存", "medium", "夸克加速组件升级缓存，不影响程序运行"),
    # v2.7 模型与编码助手更新包
    "qoderupdater": ("更新与安装缓存", "medium", "Qoder 更新安装包缓存，不影响程序运行；清理后下次更新会重新下载"),
    "trae-updater": ("更新与安装缓存", "medium", "TRAE 更新包缓存，不影响程序运行；清理后可能重新下载"),
    "update-cache": ("更新与安装缓存", "medium", "应用更新缓存，不影响程序运行；清理后可能重新下载"),
    "installer-cache": ("更新与安装缓存", "medium", "安装包缓存，不影响程序运行；清理后可能重新下载"),
    "auto-update": ("更新与安装缓存", "medium", "自动更新暂存目录，不影响程序运行"),
    "installer.exe": ("更新与安装缓存", "medium", "更新程序安装包，不影响程序运行；清理后下次更新会重新下载"),
    "setup.exe": ("更新与安装缓存", "medium", "安装程序包缓存，不影响程序运行；清理后可能需要重新下载"),
}

SESSION_NAMES = {
    "session storage": ("临时会话状态", "medium", "浏览器会话存储，清理后当前未保存的页面状态会丢失，不会导致登出"),
    "blob_storage": ("临时会话状态", "medium", "临时二进制对象存储，可能影响尚未完成的文件上传/下载"),
    "extension rules": ("扩展缓存", "medium", "扩展规则编译缓存，会重建"),
    "extension scripts": ("扩展缓存", "medium", "扩展脚本缓存，会重建"),
    "extension state": ("扩展缓存", "medium", "扩展状态缓存，可能重置部分扩展临时状态"),
    "downloadmetadata": ("临时会话状态", "medium", "下载记录元数据"),
    "shell-snapshots": ("临时会话状态", "medium", "命令行快照，影响历史回溯，不影响运行"),
    "file-history": ("临时会话状态", "medium", "文件访问历史，不影响运行"),
    "changes-detail": ("临时会话状态", "medium", "变更明细缓存，不影响运行"),
    "changes-index": ("临时会话状态", "medium", "变更索引缓存，不影响运行"),
    "artifact-index": ("临时会话状态", "medium", "产物索引缓存，不影响运行"),
    "file-tree-manifests": ("临时会话状态", "medium", "文件树缓存，不影响运行"),
    "product-snapshots": ("临时会话状态", "medium", "产品快照缓存，不影响运行"),
    "mcp-tool-list.json": ("临时会话状态", "medium", "MCP 工具列表缓存，会重新获取"),
    "plugin-status-daily.json": ("临时会话状态", "medium", "插件状态缓存，会重新生成"),
    # v2.3 智能体产物目录
    "modify_backup_v2": ("智能体产物快照", "medium", "会话内文件修改快照与可回滚产物，不影响程序运行；清理后无法回滚历史文件版本"),
    "modify_backup": ("智能体产物快照", "medium", "旧版会话文件修改快照产物，不影响程序运行；清理后无法回滚历史文件版本"),
    "opencode-plugin-artifacts": ("插件产物缓存", "medium", "插件运行产生的对象产物缓存，不影响程序运行；清理后可能重新生成"),
    "attachment-staging": ("附件暂存产物", "medium", "附件上传/下载暂存目录，可能影响未完成的附件传输，不影响程序运行"),
    ".skills.installing": ("技能安装暂存", "medium", "技能安装中的临时暂存目录，不影响程序运行"),
    # v2.6 DeepSeek Harness 会话缓存
    "session_projcache": ("临时会话缓存", "medium", "DeepSeek Harness 会话项目缓存，不影响程序运行；清理后可能重新建立索引"),
}

# 名称中包含这些片段的目录/文件，默认保护（避免误伤 DOT 开头的个人目录等）
# 仅对未命中精确白名单的名称生效，防止遮蔽已核验的精确缓存规则
PROTECTED_SUBSTRINGS = (
    "user-", "key", "token", "secret", "credential", "password", "cert",
)
# 时间戳剪贴板图片缓存：保守正则，仅匹配明确命名格式的图片文件
CLIPBOARD_IMAGE_RE = re.compile(
    r"^clipboard-\d{4}-\d{2}-\d{2}t.*\.(png|jpe?g|webp|gif)$")


def expand_path(pattern):
    return os.path.normpath(os.path.expandvars(os.path.expanduser(pattern)))


# 其余扫描根（含重叠根与产物根）：禁止作为整体条目被删除，仅展开内部识别出的缓存
NEVER_DELETE_EXACT.extend([
    "%APPDATA%\\DoubaoWork",
    "%APPDATA%\\WorkBuddy",
    "%APPDATA%\\WorkBuddy AI",
    "%USERPROFILE%\\.workbuddy-computer-use",
    "%USERPROFILE%\\.workbuddy-key-fallback",
    "%APPDATA%\\Doubao",
    "%LOCALAPPDATA%\\DoubaoIme",
    "%LOCALAPPDATA%\\DoubaoLinkRouter",
    "%APPDATA%\\QianwenShell",
    "%USERPROFILE%\\.qwenworkcn\\app-data\\com.qwenwork.qwoffice",
    "%LOCALAPPDATA%\\Quark\\aio_stat_libaem",
    "%USERPROFILE%\\.codebuddy",
    "%USERPROFILE%\\.agents",
    "%USERPROFILE%\\.quark-agent",
    "%USERPROFILE%\\.copilot",
    "%LOCALAPPDATA%\\CodeBuddyExtension",
    "%USERPROFILE%\\.xparse-cli",
    "%USERPROFILE%\\.lark-cli",
    "%USERPROFILE%\\.sheetagent",
    "%USERPROFILE%\\.our-free-model",
    "%USERPROFILE%\\.workbuddy-ai\\workspace",
    "%USERPROFILE%\\.workbuddy\\workspace",
    "%USERPROFILE%\\.workbuddy-ai\\artifact-index",
    "%USERPROFILE%\\.workbuddy\\artifact-index",
    "%USERPROFILE%\\.workbuddy-ai\\app\\attachment-staging",
    "%USERPROFILE%\\.workbuddy\\app\\attachment-staging",
    "%USERPROFILE%\\.qwenworkcn\\workspace",
    "%USERPROFILE%\\.qwenworkcn\\shell-outputs",
    "%APPDATA%\\QwenWorkCN\\agent-runtime",
    "%LOCALAPPDATA%\\DoubaoWork\\User Data\\Default\\.doubaowork\\agent_mode\\workspace",
    "%LOCALAPPDATA%\\Doubao\\User Data\\Default\\.doubao\\agent_mode\\workspace",
])

NEVER_DELETE_SET = {expand_path(p).casefold() for p in NEVER_DELETE_EXACT}
# 兜底不变量：任何扫描根都不得被整体删除（防止未来新增目标时遗漏）
NEVER_DELETE_SET |= {expand_path(p).casefold() for t in TARGETS for p, _ in t["roots"]}
# 这些目录禁止整体删除，但必须继续展开扫描其内部缓存
NO_DELETE_BUT_EXPAND = {
    expand_path(p).casefold() for p in (
        # 更新程序根目录：禁止整体删除，仅展开清理内部下载缓存
        "%LOCALAPPDATA%\\@genieworkbuddy-desktop-updater",
        "%LOCALAPPDATA%\\QianwenUpdater",
        "%LOCALAPPDATA%\\qoder-updater",
        "%LOCALAPPDATA%\\qwen-work-cn-updater",
        "%LOCALAPPDATA%\\DoubaoWork\\User Data",
        "%LOCALAPPDATA%\\DoubaoWork\\User Data\\Default",
        "%LOCALAPPDATA%\\Doubao\\User Data",
        "%LOCALAPPDATA%\\Doubao\\User Data\\Default",
        "%LOCALAPPDATA%\\Qianwen\\User Data",
        "%LOCALAPPDATA%\\Qianwen\\User Data\\Default",
        "%APPDATA%\\QwenWorkCN",
        "%USERPROFILE%\\.qwenworkcn",
        "%USERPROFILE%\\.workbuddy-ai",
        "%USERPROFILE%\\.workbuddy",
        "%USERPROFILE%\\.cache\\pip",
        "%USERPROFILE%\\.cache\\npm",
        "%USERPROFILE%\\.cache\\uv",
        "%USERPROFILE%\\.cache\\huggingface",
        # 沙箱环境 / 连接器运行时：禁止整体删除，但可展开清理内部缓存与暂存区
        "%LOCALAPPDATA%\\DoubaoWork\\User Data\\Default\\sandbox_envs_dir",
        "%LOCALAPPDATA%\\Doubao\\User Data\\Default\\sandbox_envs_dir",
        "%LOCALAPPDATA%\\DoubaoWork\\User Data\\Default\\connector_runtime",
        "%LOCALAPPDATA%\\Doubao\\User Data\\Default\\connector_runtime",
        "%LOCALAPPDATA%\\DoubaoWork\\User Data\\aha\\users",
        "%LOCALAPPDATA%\\Doubao\\User Data\\aha\\users",
        "%LOCALAPPDATA%\\DoubaoWork\\User Data\\repair",
        "%LOCALAPPDATA%\\Doubao\\User Data\\repair",
        # WorkBuddy / WorkBuddy AI 内置浏览器目录
        "%USERPROFILE%\\.workbuddy\\app",
        "%USERPROFILE%\\.workbuddy-ai\\app",
        "%USERPROFILE%\\.workbuddy\\app\\session",
        "%USERPROFILE%\\.workbuddy-ai\\app\\session",
        # 千问下载与 CLI 缓存容器
        "%USERPROFILE%\\.qwenworkcn\\qxc",
        "%USERPROFILE%\\.qwenworkcn\\.harness",
        "%USERPROFILE%\\.qwenworkcn\\.harness\\flash-cli",
        "%USERPROFILE%\\.qwenworkcn\\.harness\\flash-cli\\qwenwork",
        # 智能体产物目录：容器禁止整体删除，继续展开识别内部快照与产物缓存
        "%USERPROFILE%\\.workbuddy-ai\\workspace",
        "%USERPROFILE%\\.workbuddy-ai\\workspace\\sessions",
        "%USERPROFILE%\\.workbuddy\\workspace",
        "%USERPROFILE%\\.workbuddy\\workspace\\sessions",
        "%APPDATA%\\QwenWorkCN\\agent-runtime",
        "%APPDATA%\\QwenWorkCN\\agent-runtime\\opencode-plugin-artifacts",
        "%APPDATA%\\QwenWorkCN\\agent-runtime\\opencode-plugin-artifacts\\v1",
        # DeepSeek Harness：容器禁止整体删除，继续展开内部缓存与日志
        "%APPDATA%\\@deepseek-ai\\dsh-desktop",
        "%APPDATA%\\@deepseek-ai\\dsh-desktop\\Partitions",
        "%APPDATA%\\@deepseek-ai\\dsh-desktop\\Shared Dictionary",
        "%LOCALAPPDATA%\\@deepseek-aidsh-desktop-updater",
        "%USERPROFILE%\\.dsh",
        "%USERPROFILE%\\.dsh\\storages",
        "%USERPROFILE%\\.dsh\\storages\\remote_config",
        # 千问办公：容器禁止整体删除，继续展开内部缓存
        "%USERPROFILE%\\.qwenworkcn\\app-data",
        "%USERPROFILE%\\.qwenworkcn\\app-data\\com.qwenwork.qwoffice",
        "%APPDATA%\\QwenWorkCN\\aap-runtime",
        "%APPDATA%\\QwenWorkCN\\aap-runtime\\apps",
        "%APPDATA%\\QwenWorkCN\\aap-runtime\\processes",
        "%APPDATA%\\QwenWorkCN\\Partitions",
        "%APPDATA%\\QwenWorkCN\\Partitions\\main",
        "%APPDATA%\\QwenWorkCN\\Shared Dictionary",
        "%APPDATA%\\QwenWorkCN\\diagnostics",
        # 夸克 kbot：浏览器数据容器禁止整体删除，继续展开内部缓存
        "%LOCALAPPDATA%\\Quark\\User Data",
        "%LOCALAPPDATA%\\Quark\\User Data\\Default",
        "%LOCALAPPDATA%\\Quark\\User Data\\Default\\Cache",
        "%LOCALAPPDATA%\\Quark\\User Data\\Default\\Code Cache",
        "%LOCALAPPDATA%\\Quark\\User Data\\Default\\image_cache",
        "%LOCALAPPDATA%\\Quark\\User Data\\Default\\Service Worker",
        "%LOCALAPPDATA%\\Quark\\User Data\\Default\\pdf-viewer",
        "%LOCALAPPDATA%\\Quark\\User Data\\Crashpad",
        "%LOCALAPPDATA%\\QuarkUpdater",
        "%LOCALAPPDATA%\\QuarkUpdater\\QuarkUpdater",
        "%APPDATA%\\Quark",
        "%APPDATA%\\quark-cloud-drive",
        "%APPDATA%\\The Quark Authors",
        # v2.7 模型与编码助手：受保护容器继续展开内部缓存
        "%APPDATA%\\LobsterAI",
        "%LOCALAPPDATA%\\LobsterAI",
        "%APPDATA%\\NetEase\\LobsterAI",
        "%USERPROFILE%\\.lobsterai",
        "%APPDATA%\\Qoder",
        "%LOCALAPPDATA%\\Qoder",
        "%USERPROFILE%\\.qoder",
        "%USERPROFILE%\\.qoder-cn",
        "%APPDATA%\\TRAE",
        "%LOCALAPPDATA%\\TRAE",
        "%APPDATA%\\TraeCN",
        "%LOCALAPPDATA%\\TraeCN",
        "%USERPROFILE%\\.trae",
        "%USERPROFILE%\\.trae-cn",
        "%APPDATA%\\Cline",
        "%LOCALAPPDATA%\\Cline",
        "%USERPROFILE%\\.cline",
        "%APPDATA%\\Loomy",
        "%LOCALAPPDATA%\\Loomy",
        "%USERPROFILE%\\.loomy",
        "%APPDATA%\\Raccoon",
        "%LOCALAPPDATA%\\Raccoon",
        "%USERPROFILE%\\.raccoon",
        "%APPDATA%\\MiniMax",
        "%APPDATA%\\MiniMaxCode",
        "%LOCALAPPDATA%\\MiniMax",
        "%USERPROFILE%\\.minimax",
        "%USERPROFILE%\\.minimax-code",
        "%APPDATA%\\ZCode",
        "%LOCALAPPDATA%\\ZCode",
        "%APPDATA%\\ZhipuAI",
        "%USERPROFILE%\\.zcode",
        "%APPDATA%\\Google\\Gemini",
        "%LOCALAPPDATA%\\Google\\GeminiCLI",
        "%LOCALAPPDATA%\\gemini-cli",
        "%USERPROFILE%\\.gemini",
        "%USERPROFILE%\\.google\\gemini",
    )
}
# 动态展开分区/应用容器的直接子目录（如 Partitions/<分区ID>）
DYNAMIC_EXPAND_PARENTS = {
    expand_path(p).casefold() for p in (
        "%APPDATA%\\@deepseek-ai\\dsh-desktop\\Partitions",
        "%APPDATA%\\QwenWorkCN\\aap-runtime\\apps",
        "%APPDATA%\\QwenWorkCN\\aap-runtime\\processes",
    )
}
SESSION_CONTAINER_SET = {
    expand_path("%USERPROFILE%\\.workbuddy-ai\\workspace\\sessions").casefold(),
    expand_path("%USERPROFILE%\\.workbuddy\\workspace\\sessions").casefold(),
}
# 已核验的小型缓存容器：主扫描因公平预算未展开时，用独立小配额补扫内部白名单子项
TARGETED_EXPAND_DIRS = {
    os.path.normcase(expand_path(p)).casefold() for p in (
        "%USERPROFILE%\\.workbuddy\\clipboard-images",
        "%USERPROFILE%\\.workbuddy-ai\\clipboard-images",
        "%USERPROFILE%\\.workbuddy\\connectors-marketplace",
    )
}
TARGETED_EXPAND_LIMIT = 64


def should_expand_dir(path):
    """是否允许继续展开该受保护容器目录。"""
    f = os.path.normcase(os.path.abspath(path)).casefold()
    if f in NO_DELETE_BUT_EXPAND:
        return True
    parent = os.path.normcase(os.path.dirname(path)).casefold()
    # 动态允许 workspace/sessions/<会话ID> 与 Partitions/<分区ID> 一层
    return parent in SESSION_CONTAINER_SET or parent in DYNAMIC_EXPAND_PARENTS
TARGET_ROOT_SET = set()
for _t in TARGETS:
    for _p, _ in _t["roots"]:
        TARGET_ROOT_SET.add(expand_path(_p).casefold())


def is_reparse(path):
    try:
        st = os.lstat(path)
        return bool(getattr(st, "st_file_attributes", 0) & 0x400) or os.path.islink(path)
    except OSError:
        return False


def is_within(path, root):
    p = os.path.normcase(os.path.abspath(path)).casefold()
    r = os.path.normcase(os.path.abspath(root)).casefold()
    return p == r or p.startswith(r.rstrip("\\") + "\\")


def classify(full_path, name, is_dir, rel_parts):
    """返回 (类别, 影响等级, 运行影响说明)"""
    low = name.lower()
    folded = full_path.casefold()

    # 0. 符号链接 / 联接点：一律保护
    try:
        if is_reparse(full_path):
            return ("链接/重解析点", "protected", "链接或联接点，为避免误删目标数据，禁止清理")
    except OSError:
        pass

    # 1. 绝对禁止删除的路径
    if folded in NEVER_DELETE_SET:
        return ("核心目录", "protected", "应用根/用户核心目录，禁止整体清理；请展开后仅勾选内部缓存项")

    # 2. 精确保护名单（最高优先级，防止缓存名覆盖）
    if low in PROTECTED_NAMES:
        cat, lvl, desc = PROTECTED_NAMES[low]
        return (cat, lvl, desc + "（不影响运行，但会导致功能/数据异常，禁止清理）")

    # 数据库文件一律保护，避免破坏凭据、消息与任务记录
    if not is_dir and low.endswith(DB_SUFFIXES):
        return ("本地数据库", "protected", "数据库或索引文件，属于程序核心数据，禁止清理")

    # 针对日志文件名（如 LOG / LOG.old / xxx.pma），优先按日志文件处理
    if not is_dir and (low in LOG_EXACT_FILES or low.endswith(LOG_SUFFIXES)):
        return ("日志与诊断", "low", "运行/诊断文件，清理不影响程序运行，仅丢失排障线索")

    # 3. 精确白名单优先于子串保护：已明确登记的缓存/日志/更新/会话规则
    #    不得被 cert/token/key 等子串遮蔽（如 certificaterevocation、
    #    trusttokenkeycommitments）；更上方 PROTECTED_NAMES / NEVER_DELETE_SET /
    #    数据库与日志后缀拦截仍然优先，安全底线不变。
    if low in CACHE_NAMES:
        cat, lvl, desc = CACHE_NAMES[low]
        return (cat, lvl, desc + "；不影响程序运行")

    # 4. 精确日志/临时名单
    if low in LOG_NAMES:
        cat, lvl, desc = LOG_NAMES[low]
        return (cat, lvl, desc)

    # 5. 更新包/安装缓存（精确）
    if low in UPDATE_NAMES:
        cat, lvl, desc = UPDATE_NAMES[low]
        return (cat, lvl, desc + "；不影响程序运行")

    # 6. 临时会话/状态（精确）
    if low in SESSION_NAMES:
        cat, lvl, desc = SESSION_NAMES[low]
        return (cat, lvl, desc)

    # 保护路径片段（未命中精确白名单、但含凭据/密钥字样的未知名称仍一律保护）
    if any(s in low for s in PROTECTED_SUBSTRINGS):
        return ("凭据与密钥", "protected", "名称包含凭据/密钥特征，禁止清理以防账号或授权异常")

    # 时间戳剪贴板图片缓存（中影响，不进入默认「安全+日志」预设）
    if not is_dir and CLIPBOARD_IMAGE_RE.match(low):
        return ("临时剪贴板图片", "medium",
                "时间戳剪贴板图片缓存，清理后无法回溯历史剪贴板图片，不影响程序运行")

    # 更新组件子串规则（位于凭据子串保护之后，避免含凭据特征的未知项被放宽）
    if any(s in low for s in ("updater", "updatedownload", "-updater")):
        return ("更新与安装缓存", "medium", "更新组件缓存，清理后可能重新下载；不影响程序运行")

    # 7. 通用目录名推断（仅在已处于扫描根目录内时）
    if is_dir:
        if low.endswith("cache") and len(low) <= 24:
            return ("应用缓存", "safe", "缓存目录，程序会自动重建；不影响程序运行")
        if low in ("crashpad", "reports", "crashreports"):
            return ("崩溃转储", "low", "崩溃报告目录，不影响程序运行")
        if low.endswith("logs") or low == "telemetry":
            return ("日志与诊断", "low", "日志目录，不影响程序运行")
    else:
        if low.endswith((".pyc", ".pyo")):
            return ("Python 缓存", "safe", "Python 字节码缓存，会自动重新生成；不影响运行")
        if low.endswith((".cache", ".cached")):
            return ("应用缓存", "safe", "缓存文件，会自动重建；不影响运行")

    # 8. 默认保护（白名单原则：未识别的一律不清理）
    return ("其他业务/未知数据", "protected", "未识别为缓存或临时文件，默认保护，禁止清理以确保程序正常运行")


def dir_stats(path, max_files=DIR_STATS_MAX_FILES, with_meta=False):
    """统计目录大小与文件数，跳过重解析点/联接点（不跟随到 C 盘外）。

    达到 max_files 时返回 truncated=True，避免静默截断导致大小失真。
    """
    total = 0
    count = 0
    truncated = False
    if is_reparse(path):
        return (0, 0, True) if with_meta else (0, 0)
    stack = [path]
    while stack:
        cur = stack.pop()
        try:
            with os.scandir(cur) as it:
                for e in it:
                    try:
                        st = e.stat(follow_symlinks=False)
                        if e.is_symlink() or (getattr(st, "st_file_attributes", 0) & 0x400):
                            continue
                        if e.is_dir(follow_symlinks=False):
                            stack.append(e.path)
                        else:
                            total += st.st_size
                            count += 1
                            if count >= max_files:
                                truncated = True
                                break
                    except OSError:
                        continue
        except OSError:
            continue
        if truncated:
            break
    return (total, count, truncated) if with_meta else (total, count)


def _norm_key(path):
    """统一路径键：大小写无关、分隔符统一为 '/'，供 bisect 区间去重使用。"""
    return os.path.normcase(os.path.abspath(path)).casefold().replace("\\", "/")


def dir_stats_cached(path, cache, max_files=DIR_STATS_MAX_FILES):
    """按 (路径, max_files) 缓存 (size, file_count, truncated, preview)，避免不同上限互相污染。"""
    key = (_norm_key(path), max_files)
    hit = cache.get(key)
    if hit is not None:
        return hit
    total, count, truncated = dir_stats(path, max_files=max_files, with_meta=True)
    preview = ""
    try:
        with os.scandir(path) as it:
            names = [e.name for e in it]
        if names:
            preview = "、".join(sorted(names[:8]))
            if len(names) > 8:
                preview += "…"
    except OSError:
        pass
    if truncated:
        note = f"文件数超过 {max_files} 上限，大小为部分统计"
        preview = (preview + "；" if preview else "") + note
    result = (total, count, truncated, preview)
    cache[key] = result
    return result


def _sorted_keys(items):
    """返回条目的规范化路径有序列表（用于 bisect 区间去重）。"""
    return sorted({_norm_key(it.path) for it in items})


def has_descendant_key(key, sorted_keys):
    """有序路径集合中是否存在 key 的后代（严格带路径分隔符）。"""
    prefix = _norm_key(key).rstrip("/") + "/"
    i = bisect.bisect_left(sorted_keys, prefix)
    return i < len(sorted_keys) and sorted_keys[i].startswith(prefix)


def has_ancestor_key(key, sorted_keys):
    """有序路径集合中是否存在 key 的祖先（逐层向上二分查找）。"""
    parent = _norm_key(key).rsplit("/", 1)[0]
    while "/" in parent:
        i = bisect.bisect_left(sorted_keys, parent)
        if i < len(sorted_keys) and sorted_keys[i] == parent:
            return True
        parent = parent.rsplit("/", 1)[0]
    return False


def effective_summary_items(items):
    """汇总去重口径：仅统计「叶子」条目（列表中无后代），单条展示大小保持不变。

    受保护容器递归统计了全部子文件，展开后子项又独立入列；只保留叶子条目后，
    各汇总卡片为不重叠的占用并集，total = cleanable + caution + protected。
    """
    keys = _sorted_keys(items)
    seen = set()
    out = []
    for it in items:
        k = _norm_key(it.path)
        if k in seen:
            continue
        seen.add(k)
        if not has_descendant_key(k, keys):
            out.append(it)
    return out


def prune_covered_items(items):
    """清理去重：移除被同批上级目录覆盖的后代项，返回 (保留项, 被覆盖项)。"""
    keys = _sorted_keys(items)
    seen = set()
    kept, removed = [], []
    for it in items:
        k = _norm_key(it.path)
        if k in seen:
            removed.append(it)
            continue
        seen.add(k)
        if has_ancestor_key(k, keys):
            removed.append(it)
        else:
            kept.append(it)
    return kept, removed


def get_running_targets():
    """通过 tasklist 检测目标程序是否正在运行。"""
    running = {}
    try:
        out = subprocess.check_output(
            ["tasklist", "/FO", "CSV", "/NH"],
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
            stderr=subprocess.DEVNULL, timeout=8,
        ).decode("utf-8", errors="ignore")
    except Exception:
        return running
    lines = [ln.strip().strip('"').split('","') for ln in out.splitlines() if ln.strip()]
    procs = [(parts[0].lower().rstrip('"')) for parts in lines if parts]
    for t in TARGETS:
        hits = sorted({p for p in t["processes"] if p.lower() in procs})
        if hits:
            running[t["id"]] = hits
    return running


def format_size(n):
    if n < 1024:
        return f"{n} B"
    for unit in ("KB", "MB", "GB"):
        n /= 1024.0
        if n < 1024 or unit == "GB":
            return f"{n:.2f} {unit}"


# --------------------------------------------------------------------------- #
# 在线检查更新与自更新
# --------------------------------------------------------------------------- #
def parse_version(text):
    m = re.search(r"(\d+)\.(\d+)(?:\.(\d+))?", str(text or ""))
    return tuple(int(x or 0) for x in m.groups()) if m else (0, 0, 0)


def load_skipped_tag():
    try:
        with open(UPDATE_SKIP_FILE, "r", encoding="utf-8") as f:
            return str(json.load(f).get("skip_tag", ""))
    except Exception:
        return ""


def save_skipped_tag(tag):
    try:
        with open(UPDATE_SKIP_FILE, "w", encoding="utf-8") as f:
            json.dump({"skip_tag": tag}, f, ensure_ascii=False)
    except Exception:
        pass


def load_clean_history():
    """读取清理历史记录（每次清理的时间、条目、大小与备份情况）。"""
    try:
        if os.path.isfile(CLEAN_HISTORY_FILE):
            with open(CLEAN_HISTORY_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, list):
                return data
    except Exception:
        pass
    return []


def save_clean_history(records):
    try:
        with open(CLEAN_HISTORY_FILE, "w", encoding="utf-8") as f:
            json.dump(records[-MAX_HISTORY_RECORDS:], f, ensure_ascii=False, indent=1)
    except Exception:
        pass


def _url_open(opener, req, timeout):
    """统一 urlopen 入口，允许单元测试注入 mock opener。"""
    if opener is not None:
        return opener.open(req, timeout=timeout)
    return urllib.request.urlopen(req, timeout=timeout)


def _close_response(resp):
    close = getattr(resp, "close", None)
    if callable(close):
        close()


def _is_github_asset_url(url):
    """校验原始下载 URL 为 https 且主机在 GitHub 资产白名单内。"""
    try:
        parts = urllib.parse.urlsplit(str(url or ""))
    except Exception:
        return False
    if parts.scheme.lower() != "https" or not parts.hostname:
        return False
    if parts.username or parts.password or parts.port not in (None, 443):
        return False
    return parts.hostname.lower() in GITHUB_ASSET_HOSTS


def validate_release_info(data):
    """严格校验 Release API 响应，返回规范化更新信息；异常响应直接拒绝。"""
    if not isinstance(data, dict):
        raise ValueError("更新响应格式无效")
    tag = str(data.get("tag_name") or "").strip()
    if not tag or parse_version(tag) <= (0, 0, 0):
        raise ValueError("更新响应缺少有效版本号")
    assets = data.get("assets")
    if not isinstance(assets, list):
        raise ValueError("更新响应缺少资产列表")
    exe_assets = [a for a in assets
                  if isinstance(a, dict)
                  and str(a.get("name") or "").lower().endswith(".exe")]
    if not exe_assets:
        raise ValueError("更新响应缺少 exe 安装包")
    asset = exe_assets[0]
    asset_url = str(asset.get("browser_download_url") or "")
    if not _is_github_asset_url(asset_url):
        raise ValueError("更新响应中的下载地址不在可信主机白名单内")
    size = asset.get("size")
    if isinstance(size, bool) or not isinstance(size, int) or size <= 0:
        raise ValueError("更新响应中的文件大小无效")
    digest = str(asset.get("digest") or data.get("digest") or "").strip()
    if not digest:
        sha256 = ""  # 兼容未提供 digest 的旧响应
    else:
        m = SHA256_RE.match(digest)
        if not m:
            raise ValueError("更新响应中的文件摘要无效")
        sha256 = m.group(1).lower()
    html_url = str(data.get("html_url") or UPDATE_PAGE)
    if not html_url.startswith("https://github.com/"):
        html_url = UPDATE_PAGE
    return {
        "tag": tag,
        "name": str(data.get("name") or ""),
        "body": str(data.get("body") or ""),
        "url": html_url,
        "published": str(data.get("published_at") or "")[:10],
        "asset_url": asset_url,
        "asset_name": str(asset.get("name") or ""),
        "size": size,
        "sha256": sha256,
    }


def fetch_latest_release(timeout=6, opener=None):
    """直连只读获取 GitHub 最新 Release 信息并严格校验响应。"""
    req = urllib.request.Request(UPDATE_API, headers={
        "Accept": "application/vnd.github+json",
        "User-Agent": f"AgentCleaner/{APP_VERSION}",
    })
    resp = _url_open(opener, req, timeout)
    try:
        data = json.loads(resp.read().decode("utf-8", errors="replace"))
    finally:
        _close_response(resp)
    return validate_release_info(data)


def fetch_latest_release_via_proxy(timeout=6, opener=None):
    """依次尝试内置加速代理预设检查更新；任一成功即返回校验后的信息。"""
    for prefix in GH_PROXY_PREFIXES:
        req = urllib.request.Request(prefix + UPDATE_API, headers={
            "Accept": "application/vnd.github+json",
            "User-Agent": f"AgentCleaner/{APP_VERSION}",
        })
        try:
            resp = _url_open(opener, req, timeout)
            try:
                data = json.loads(resp.read().decode("utf-8", errors="replace"))
            finally:
                _close_response(resp)
            return validate_release_info(data)
        except Exception:
            continue
    # 统一抛出不含任何具体代理域名的通用错误文案
    raise RuntimeError(GH_PROXY_ERROR)


def probe_download_speed(url, use_proxy, timeout=7, opener=None):
    """对直连或加速代理测速（Range 片段请求），只返回数值结果，不泄露域名。"""
    if not _is_github_asset_url(url):
        return {"ok": False, "speed": 0.0, "bytes": 0, "elapsed": 0.0}
    candidates = list(GH_PROXY_PREFIXES) if use_proxy else [""]
    for prefix in candidates:
        target = prefix + url
        start = time.monotonic()
        got = 0
        try:
            req = urllib.request.Request(target, headers={
                "User-Agent": f"AgentCleaner/{APP_VERSION}",
                "Range": f"bytes=0-{PROBE_RANGE_BYTES - 1}",
            })
            resp = _url_open(opener, req, timeout=timeout)
            try:
                status = getattr(resp, "status", None)
                if status is None:
                    status = getattr(resp, "code", 200)
                if int(status) >= 400:
                    continue
                while got < PROBE_RANGE_BYTES:
                    chunk = resp.read(min(65536, PROBE_RANGE_BYTES - got))
                    if not chunk:
                        break
                    got += len(chunk)
                    if time.monotonic() - start >= timeout:
                        break
            finally:
                _close_response(resp)
        except Exception:
            continue
        elapsed = max(time.monotonic() - start, 0.001)
        if got >= 1024:
            return {"ok": True, "speed": got / elapsed, "bytes": got,
                    "elapsed": elapsed}
    return {"ok": False, "speed": 0.0, "bytes": 0, "elapsed": 0.0}


def download_update(url, dest, progress_cb=None, timeout=90, expected_size=0,
                    opener=None):
    """下载单个 URL 到 dest；优先用 Content-Length，缺失时用 expected_size 保证进度百分比正确。"""
    req = urllib.request.Request(url, headers={"User-Agent": f"AgentCleaner/{APP_VERSION}"})
    resp = _url_open(opener, req, timeout)
    try:
        headers = getattr(resp, "headers", None) or {}
        total = int(headers.get("Content-Length") or 0) or int(expected_size or 0)
        done = 0
        with open(dest, "wb") as f:
            while True:
                chunk = resp.read(65536)
                if not chunk:
                    break
                f.write(chunk)
                done += len(chunk)
                if progress_cb and total:
                    progress_cb(min(done, total), total)
    finally:
        _close_response(resp)
    return dest


def _remove_quiet(path):
    try:
        if os.path.isfile(path):
            os.remove(path)
    except OSError:
        pass


def download_selected(url, dest, expected_size=0, expected_sha256="",
                      use_proxy=False, progress_cb=None, timeout=90, opener=None):
    """严格按用户选择下载并校验；选代理只用代理预设，选直连只直连，绝不自动切换。"""
    if not _is_github_asset_url(url):
        raise ValueError("更新下载地址不在可信主机白名单内")
    expected_size = int(expected_size or 0)
    expected_sha256 = str(expected_sha256 or "").strip().lower()
    if expected_sha256 and not re.fullmatch(r"[0-9a-f]{64}", expected_sha256):
        raise ValueError("发布信息中的 SHA-256 校验值无效")
    candidates = [prefix + url for prefix in GH_PROXY_PREFIXES] if use_proxy else [url]
    last_exc = None
    for candidate in candidates:
        _remove_quiet(dest)
        try:
            download_update(candidate, dest, progress_cb, timeout,
                            expected_size, opener)
            verify_update_file(dest, expected_size, expected_sha256)
            return dest
        except Exception as exc:
            last_exc = exc
            _remove_quiet(dest)
    if use_proxy:
        raise RuntimeError(GH_PROXY_ERROR)
    raise RuntimeError(str(last_exc or "下载新版本失败"))


def verify_update_file(dest, expected_size=0, expected_sha256=""):
    """校验下载的新版本 exe：存在、大小合理、PE 头有效，且按发布信息校验 SHA-256。"""
    if not os.path.isfile(dest):
        raise RuntimeError("下载的新版本文件不存在")
    size = os.path.getsize(dest)
    if size < 1024 * 1024:
        raise RuntimeError(f"下载文件过小（{format_size(size)}），可能不是有效的程序文件")
    if expected_size and size != int(expected_size):
        raise RuntimeError(f"下载文件大小与发布信息不一致（期望 {format_size(int(expected_size))}，"
                           f"实际 {format_size(size)}）")
    expected_sha256 = str(expected_sha256 or "").strip().lower()
    if expected_sha256 and not re.fullmatch(r"[0-9a-f]{64}", expected_sha256):
        raise RuntimeError("发布信息中的 SHA-256 校验值无效")
    h = hashlib.sha256()
    with open(dest, "rb") as f:
        head = f.read(2)
        if head != b"MZ":
            raise RuntimeError("下载文件不是有效的 Windows 可执行文件")
        h.update(head)
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    if expected_sha256 and h.hexdigest() != expected_sha256:
        raise RuntimeError("下载文件的 SHA-256 与发布信息不一致，已拒绝替换")
    return size


def _ps_quote(value):
    """PowerShell 单引号字符串转义（含中文与空格路径）。"""
    return str(value).replace("'", "''")


def build_update_dest_path(target_exe, version_tag):
    """计算新版本文件的另存路径：与旧程序同目录、文件名带 -v{版本} 后缀。

    target_exe 支持中文与空格路径；version_tag 允许带前导 v/V（如 v2.8.3 / V2.8.3）。
    返回值始终是绝对路径，且保证与旧程序路径不同（绝不覆盖旧程序）。
    参数非法（缺少路径或版本号）时抛出 ValueError。
    """
    target_exe = str(target_exe or "").strip()
    if not target_exe:
        raise ValueError("缺少当前运行程序路径，无法确定新版本保存位置")
    ver = re.sub(r"^[vV]+", "", str(version_tag or "").strip()).strip()
    # 版本号只允许作为文件名片段使用：剔除 Windows 非法文件名字符与换行
    ver = re.sub(r'[\\/:*?"<>|\r\n\t]+', "-", ver).strip(" .")
    if not ver:
        raise ValueError("缺少有效的新版本号，无法生成新版本文件名")
    abs_target = os.path.abspath(target_exe)
    directory = os.path.dirname(abs_target)
    stem = os.path.splitext(os.path.basename(abs_target))[0] or APP_TITLE
    dest = os.path.join(directory, f"{stem}-v{ver}.exe")
    if os.path.normcase(dest) == os.path.normcase(abs_target):
        raise ValueError("新版本保存路径不能与当前运行程序相同")
    return dest


def check_update_dest_writable(dest_dir, need_bytes=0):
    """检查新版本目标目录是否可写、剩余空间是否足够；不可用时抛出 RuntimeError。

    在启动更新辅助进程之前做前置检查，避免目录无权限或磁盘不足时静默等待重试。
    """
    dest_dir = str(dest_dir or "")
    if not dest_dir:
        raise RuntimeError("新版本保存目录无效")
    if not os.path.isdir(dest_dir):
        try:
            os.makedirs(dest_dir, exist_ok=True)
        except OSError as exc:
            raise RuntimeError(f"无法创建新版本保存目录：{dest_dir}（{exc}）") from exc
    probe = os.path.join(dest_dir, f".agent_cleaner_write_test_{os.getpid()}.tmp")
    try:
        with open(probe, "wb") as f:
            f.write(b"ok")
        os.remove(probe)
    except OSError as exc:
        _remove_quiet(probe)
        raise RuntimeError(f"新版本保存目录不可写：{dest_dir}（{exc}）") from exc
    need_bytes = int(need_bytes or 0)
    if need_bytes > 0:
        try:
            free = int(shutil.disk_usage(dest_dir).free)
        except OSError:
            free = 0
        if free and free < need_bytes:
            raise RuntimeError(
                f"磁盘剩余空间不足：需要 {format_size(need_bytes)}，"
                f"剩余 {format_size(free)}")


def launch_update_helper(src_exe, target_exe, pid, expected_size=0,
                         expected_sha256="", version_tag="", open_folder=True,
                         parent_pid=None, wait_attempts=120, copy_attempts=60,
                         show_message=True):
    """启动外部更新辅助进程：把已校验的新版本另存为带版本号的文件，绝不覆盖旧程序。

    辅助脚本（PowerShell，独立进程，主程序随后立即干净退出）的流程：
      1. 等待旧进程退出（默认 120 × 500ms）；PyInstaller onefile 外层引导进程可能
         短暂占用 exe，冻结环境会自动把父进程 pid 一并纳入等待；
      2. 把临时下载文件复制到最终目标路径 dst（与旧程序同目录、文件名带 -v{版本}
         后缀），Copy-Item 失败最多重试 60 次（每次 500ms）；dst 已存在且大小与
         SHA-256 与发布信息一致时直接复用，不重复写入；
      3. 复制完成后校验 dst 的大小与 SHA-256，只有校验通过才删除临时下载文件、
         用 explorer.exe /select 打开新版本所在文件夹并选中新文件，同时写日志；
      4. 复制或校验失败：写日志并弹出 Windows 提示框说明原因与日志路径，
         不启动坏文件、不修改旧程序，并清理掉未通过校验的新文件；
      5. 脚本结束自删 apply_update.ps1，保留 apply_update.log（位于临时更新目录）。

    参数：
      src_exe: 已下载并校验通过的临时文件路径。
      target_exe: 当前运行的旧程序路径（只用于推导目录与文件名，绝不写入）。
      pid: 旧进程 pid。
      expected_size / expected_sha256: 发布信息中的大小与 SHA-256。
      version_tag: 发布 tag（如 v2.8.3），用于生成新版本文件名。
      open_folder: 成功后是否用 explorer /select 打开新版本所在文件夹（测试可关）。
      parent_pid: 需要一并等待的父进程 pid；None 时在冻结环境取 os.getppid()。
      wait_attempts / copy_attempts / show_message: 等待与重试次数、提示框开关
        （默认 120 / 60 / True，自动化测试可调小或关闭以避免真实弹窗阻塞）。
    返回：最终目标路径 dst。
    """
    expected_size = int(expected_size or 0)
    expected_sha256 = str(expected_sha256 or "").strip().lower()
    if expected_sha256 and not re.fullmatch(r"[0-9a-f]{64}", expected_sha256):
        raise ValueError("发布信息中的 SHA-256 校验值无效")
    src_abs = os.path.abspath(str(src_exe or ""))
    if not src_abs or not os.path.isfile(src_abs):
        raise RuntimeError("待另存的新版本文件不存在，无法启动更新辅助进程")
    dst = build_update_dest_path(target_exe, version_tag)
    if os.path.normcase(src_abs) == os.path.normcase(os.path.abspath(dst)):
        raise ValueError("临时下载文件与最终目标路径不能相同")
    pid = int(pid or 0)
    if pid < 0:
        raise ValueError("无效的进程号")
    if parent_pid is None:
        parent_pid = os.getppid() if getattr(sys, "frozen", False) else 0
    parent_pid = int(parent_pid or 0)
    if parent_pid == pid:
        parent_pid = 0
    wait_attempts = max(1, int(wait_attempts or 120))
    copy_attempts = max(1, int(copy_attempts or 60))
    check_update_dest_writable(os.path.dirname(dst), os.path.getsize(src_abs))

    workdir = os.path.dirname(src_abs)
    script = os.path.join(workdir, "apply_update.ps1")
    log = os.path.join(workdir, "apply_update.log")
    _remove_quiet(log)
    ps = ("$waitPid = %d\r\n"
          "$parentPid = %d\r\n"
          "$src = '%s'\r\n"
          "$dst = '%s'\r\n"
          "$oldExe = '%s'\r\n"
          "$log = '%s'\r\n"
          "$expectedSize = %d\r\n"
          "$expectedHash = '%s'\r\n"
          "$openFolder = %s\r\n"
          "$showMessage = %s\r\n"
          "$boxTitle = '智能体清理助手 更新'\r\n"
          "function Write-Log($m) {\r\n"
          "  try { Add-Content -LiteralPath $log -Value ((Get-Date -Format 'yyyy-MM-dd HH:mm:ss') + ' ' + $m) -Encoding UTF8 } catch {}\r\n"
          "}\r\n"
          "function Show-Box($text, $kind) {\r\n"
          "  try {\r\n"
          "    Add-Type -AssemblyName System.Windows.Forms\r\n"
          "    if ($kind -eq 'error') {\r\n"
          "      [System.Windows.Forms.MessageBox]::Show($text, $boxTitle, [System.Windows.Forms.MessageBoxButtons]::OK, [System.Windows.Forms.MessageBoxIcon]::Error) | Out-Null\r\n"
          "    } else {\r\n"
          "      [System.Windows.Forms.MessageBox]::Show($text, $boxTitle, [System.Windows.Forms.MessageBoxButtons]::OK, [System.Windows.Forms.MessageBoxIcon]::Information) | Out-Null\r\n"
          "    }\r\n"
          "  } catch {}\r\n"
          "}\r\n"
          "Write-Log ('helper started: oldPid=' + $waitPid + ' parentPid=' + $parentPid)\r\n"
          "Write-Log ('src=' + $src)\r\n"
          "Write-Log ('dst=' + $dst + ' | old exe must stay untouched: ' + $oldExe)\r\n"
          "for ($i = 0; $i -lt %d; $i++) {\r\n"
          "  $alive = $false\r\n"
          "  if ($waitPid -gt 0) { if (Get-Process -Id $waitPid -ErrorAction SilentlyContinue) { $alive = $true } }\r\n"
          "  if ($parentPid -gt 0) { if (Get-Process -Id $parentPid -ErrorAction SilentlyContinue) { $alive = $true } }\r\n"
          "  if (-not $alive) { break }\r\n"
          "  Start-Sleep -Milliseconds 500\r\n"
          "}\r\n"
          "Write-Log 'old process exited (or wait timeout reached)'\r\n"
          "$reused = $false\r\n"
          "$copied = $false\r\n"
          "if (Test-Path -LiteralPath $dst) {\r\n"
          "  $existingOk = $false\r\n"
          "  try {\r\n"
          "    $existSize = (Get-Item -LiteralPath $dst).Length\r\n"
          "    $existSizeOk = (($expectedSize -le 0) -and ($existSize -ge 1048576)) -or (($expectedSize -gt 0) -and ($existSize -eq $expectedSize))\r\n"
          "    $existHashOk = $true\r\n"
          "    if ($expectedHash -ne '') {\r\n"
          "      $existHash = (Get-FileHash -LiteralPath $dst -Algorithm SHA256).Hash.ToLowerInvariant()\r\n"
          "      $existHashOk = ($existHash -eq $expectedHash)\r\n"
          "    }\r\n"
          "    $existingOk = ($existSizeOk -and $existHashOk)\r\n"
          "  } catch {\r\n"
          "    Write-Log ('existing file check failed: ' + $_.Exception.Message)\r\n"
          "  }\r\n"
          "  if ($existingOk) { $reused = $true; Write-Log 'existing versioned file matches release info, reuse it' }\r\n"
          "}\r\n"
          "if (-not $reused) {\r\n"
          "  for ($i = 0; $i -lt %d; $i++) {\r\n"
          "    try {\r\n"
          "      Copy-Item -LiteralPath $src -Destination $dst -Force -ErrorAction Stop\r\n"
          "      $copied = $true\r\n"
          "      break\r\n"
          "    } catch {\r\n"
          "      Write-Log ('copy retry ' + $i + ': ' + $_.Exception.Message)\r\n"
          "      Start-Sleep -Milliseconds 500\r\n"
          "    }\r\n"
          "  }\r\n"
          "}\r\n"
          "if ($reused -or $copied) {\r\n"
          "  $actualSize = 0\r\n"
          "  try { $actualSize = (Get-Item -LiteralPath $dst).Length } catch { Write-Log ('stat failed: ' + $_.Exception.Message) }\r\n"
          "  $sizeOk = ($actualSize -ge 1048576) -and (($expectedSize -le 0) -or ($actualSize -eq $expectedSize))\r\n"
          "  $hashOk = $true\r\n"
          "  $actualHash = ''\r\n"
          "  if ($expectedHash -ne '') {\r\n"
          "    try {\r\n"
          "      $actualHash = (Get-FileHash -LiteralPath $dst -Algorithm SHA256).Hash.ToLowerInvariant()\r\n"
          "      $hashOk = ($actualHash -eq $expectedHash)\r\n"
          "    } catch {\r\n"
          "      $hashOk = $false\r\n"
          "      Write-Log ('hash failed: ' + $_.Exception.Message)\r\n"
          "    }\r\n"
          "  }\r\n"
          "  if ($sizeOk -and $hashOk) {\r\n"
          "    Write-Log ('verify ok: size=' + $actualSize + ' hashOk=' + $hashOk + ' newFile=' + $dst)\r\n"
          "    try { Remove-Item -LiteralPath $src -Force -ErrorAction Stop } catch { Write-Log ('temp cleanup failed: ' + $_.Exception.Message) }\r\n"
          "    if ($openFolder) {\r\n"
          "      try { Start-Process -FilePath 'explorer.exe' -ArgumentList ('/select,\"' + $dst + '\"') } catch { Write-Log ('open folder failed: ' + $_.Exception.Message) }\r\n"
          "    }\r\n"
          "    if ($showMessage) {\r\n"
          "      Show-Box ('新版本已保存到：' + $dst + \"`r`n旧程序未被替换，可继续使用；确认无误后请手动运行新版本。\" + \"`r`n更新日志：\" + $log) 'info'\r\n"
          "    }\r\n"
          "  } else {\r\n"
          "    Write-Log ('verify FAILED: size=' + $actualSize + ' expectedSize=' + $expectedSize + ' hashOk=' + $hashOk + ' actualHash=' + $actualHash)\r\n"
          "    try { Remove-Item -LiteralPath $dst -Force -ErrorAction Stop; Write-Log 'removed unverified new file' } catch { Write-Log ('remove unverified failed: ' + $_.Exception.Message) }\r\n"
          "    if ($showMessage) {\r\n"
          "      Show-Box ('新版本文件校验失败，已放弃更新，旧程序未被修改可继续使用。' + \"`r`n原因：文件大小或 SHA-256 与发布信息不一致。\" + \"`r`n详情见日志：\" + $log) 'error'\r\n"
          "    }\r\n"
          "  }\r\n"
          "} else {\r\n"
          "  Write-Log ('copy FAILED: cannot write ' + $dst)\r\n"
          "  if ($showMessage) {\r\n"
          "    Show-Box ('无法写入新版本文件，已放弃更新，旧程序未被修改可继续使用。' + \"`r`n目标路径：\" + $dst + \"`r`n请检查目录写入权限或磁盘空间，详情见日志：\" + $log) 'error'\r\n"
          "  }\r\n"
          "}\r\n"
          "Remove-Item -LiteralPath $MyInvocation.MyCommand.Path -Force -ErrorAction SilentlyContinue\r\n"
          ) % (pid, parent_pid, _ps_quote(src_abs), _ps_quote(dst),
               _ps_quote(target_exe), _ps_quote(log), expected_size,
               _ps_quote(expected_sha256), "$true" if open_folder else "$false",
               "$true" if show_message else "$false", wait_attempts, copy_attempts)
    try:
        with open(script, "w", encoding="utf-8-sig") as f:
            f.write(ps)
    except OSError as exc:
        raise RuntimeError(f"无法写出更新辅助脚本：{exc}") from exc
    ps_exe = os.path.join(os.environ.get("SystemRoot", r"C:\Windows"), "System32",
                          "WindowsPowerShell", "v1.0", "powershell.exe")
    if not os.path.isfile(ps_exe):
        ps_exe = "powershell.exe"
    try:
        subprocess.Popen(
            [ps_exe, "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script],
            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    except OSError as exc:
        _remove_quiet(script)
        raise RuntimeError(f"无法启动更新辅助进程：{exc}") from exc
    return dst


class Item:
    __slots__ = ("key", "target_id", "target_name", "path", "name", "is_dir",
                 "category", "impact", "reason", "size", "file_count", "mtime",
                 "preview", "selected", "truncated")

    def __init__(self, **kw):
        for k in self.__slots__:
            setattr(self, k, kw.get(k, False if k == "truncated" else None))
        self.selected = False


# --------------------------------------------------------------------------- #
# 回收站删除 (Windows SHFileOperationW)
# --------------------------------------------------------------------------- #
class SHFILEOPSTRUCTW(ctypes.Structure):
    _fields_ = [
        ("hwnd", wintypes.HWND),
        ("wFunc", wintypes.UINT),
        ("pFrom", wintypes.LPCWSTR),
        ("pTo", wintypes.LPCWSTR),
        ("fFlags", wintypes.WORD),
        ("fAnyOperationsAborted", wintypes.BOOL),
        ("hNameMappings", wintypes.LPVOID),
        ("lpszProgressTitle", wintypes.LPCWSTR),
    ]


FO_DELETE = 3
FOF_ALLOWUNDO = 0x0040
FOF_NOCONFIRMATION = 0x0010
FOF_SILENT = 0x0004
FOF_NOERRORUI = 0x0400


def send_to_recycle_bin(path):
    clean = os.path.normpath(path).rstrip("\\")
    if not clean or clean == os.path.splitdrive(clean)[0] + "\\":
        return False, "拒绝删除盘符根目录"
    op = SHFILEOPSTRUCTW()
    op.hwnd = None
    op.wFunc = FO_DELETE
    op.pFrom = clean + "\0\0"
    op.pTo = None
    op.fFlags = FOF_ALLOWUNDO | FOF_NOCONFIRMATION | FOF_SILENT | FOF_NOERRORUI
    op.fAnyOperationsAborted = False
    op.hNameMappings = None
    op.lpszProgressTitle = None
    try:
        rc = ctypes.windll.shell32.SHFileOperationW(ctypes.byref(op))
    except Exception as e:
        return False, f"系统调用失败: {e}"
    if rc != 0 or op.fAnyOperationsAborted:
        return False, f"回收站操作返回码 {rc}"
    if os.path.exists(clean):
        return False, "文件仍存在（可能被占用或路径过长）"
    return True, "已移入回收站"


def analyze_failure(reason, path=""):
    """把底层失败信息翻译成用户可读的原因分析（含处理建议）。"""
    raw = str(reason or "").strip()
    low = raw.casefold()
    code = None
    m = re.search(r"返回码\s*(0x[0-9a-fA-F]+|\d+)", raw)
    if m:
        tok = m.group(1)
        try:
            code = int(tok, 16 if tok.lower().startswith("0x") else 10)
        except ValueError:
            code = None
    if "拒绝删除盘符根目录" in raw:
        return "路径异常：目标被识别为盘符根目录，已按安全策略拒绝清理"
    if "备份失败" in raw:
        detail = raw.split("备份失败：", 1)[-1].strip()
        dl = detail.casefold()
        if any(k in dl for k in ("no space", "空间不足", "errno 28")):
            return "备份失败：磁盘空间不足，已跳过该条目（未删除），可释放空间后重试"
        if any(k in dl for k in ("permission", "拒绝访问", "access is denied", "errno 13")):
            return "备份失败：权限不足或文件被占用，已跳过该条目（未删除），可关闭相关程序或以管理员身份重试"
        return f"备份失败：{detail or '未知原因'}（已跳过该条目，未删除）"
    if "条目已不存在" in raw or code in (2, 3) or any(
            k in low for k in ("filenotfound", "cannot find", "系统找不到")):
        return "路径不存在：清理前校验时发现条目已消失（可能已被程序自身清理或移动）"
    if "文件仍存在" in raw:
        return "未能移入回收站：文件仍存在（可能被占用、只读或路径过长）"
    if code in (32, 33) or any(k in low for k in ("sharing violation", "正在使用", "被占用", "in use")):
        return "文件被占用：正被其他程序打开或写入（请关闭对应智能体 / 编辑器后重试）"
    if code in (5, 120) or any(k in low for k in ("access is denied", "拒绝访问", "permission")):
        return "权限不足：文件只读或受系统保护（可尝试以管理员身份运行后重试）"
    if code == 124:
        return "共享冲突：其他程序正在访问该路径（请关闭相关程序后重试）"
    if code in (123, 206) or any(k in low for k in ("路径过长", "too long", "filename")):
        return "路径过长或包含非法字符，Windows 无法将其移入回收站"
    if code is not None:
        return f"回收站操作失败（系统返回码 {code}）：可能被占用、权限不足或文件受保护"
    return raw or "未知原因"


def backup_item(src, backup_root, target_id):
    """把单个条目按相对结构备份到 backup_root，返回 (是否成功, 备份路径, 说明)"""
    try:
        drive, _ = os.path.splitdrive(src)
        rel = os.path.relpath(src, drive + "\\")
        dst = os.path.join(backup_root, target_id, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        if os.path.isdir(src):
            shutil.copytree(src, dst, symlinks=False, dirs_exist_ok=True)
        else:
            shutil.copy2(src, dst)
        # 校验存在性
        if not os.path.exists(dst):
            return False, dst, "备份目标不存在"
        return True, dst, "备份完成"
    except Exception as e:
        return False, "", str(e)


def enable_tree_column_resize(tree, min_width=45):
    """允许在表头分隔线拖动调整列宽（含「路径」列），并显示可拖拽光标。"""
    st = {"col": None, "x": 0, "w": 0}

    def _motion(e):
        try:
            tree.configure(cursor="sizeew" if tree.identify_region(e.x, e.y) == "separator" else "")
        except tk.TclError:
            pass

    def _press(e):
        try:
            if tree.identify_region(e.x, e.y) != "separator":
                return
            col = tree.identify_column(max(0, e.x - 3))
            if not col or col == "#0":
                return
            st["col"], st["x"], st["w"] = col, e.x, int(tree.column(col, "width"))
        except tk.TclError:
            st["col"] = None

    def _drag(e):
        if st["col"]:
            try:
                tree.column(st["col"], width=max(min_width, st["w"] + (e.x - st["x"])))
            except tk.TclError:
                pass

    def _release(_e):
        st["col"] = None

    tree.bind("<Motion>", _motion, add="+")
    tree.bind("<ButtonPress-1>", _press, add="+")
    tree.bind("<B1-Motion>", _drag, add="+")
    tree.bind("<ButtonRelease-1>", _release, add="+")


class AutoScrollbar(ttk.Scrollbar):
    """可拖动滑块/箭头的滚动条：仅当内容超出可视区域时显示，否则自动隐藏。"""

    def __init__(self, master=None, **kw):
        super().__init__(master, **kw)
        self._layout = None
        self._kw = {}
        self._visible = True

    def pack(self, **kw):
        self._layout, self._kw, self._visible = "pack", dict(kw), True
        super().pack(**kw)

    def grid(self, **kw):
        self._layout, self._kw, self._visible = "grid", dict(kw), True
        super().grid(**kw)

    def set(self, lo, hi):
        need = not (float(lo) <= 0.0 and float(hi) >= 1.0)
        try:
            if need and not self._visible and self._layout:
                (self.grid if self._layout == "grid" else self.pack)(**self._kw)
                self._visible = True
            elif not need and self._visible:
                (self.grid_remove if self._layout == "grid" else self.pack_forget)()
                self._visible = False
        except tk.TclError:
            pass
        super().set(lo, hi)


def attach_scrollbars(widget, frame, horizontal=True):
    """在 frame（同时为 widget 的父容器）内网格布局：左右垂直 + 底部水平按需滚动条。"""
    frame.columnconfigure(1, weight=1)
    frame.rowconfigure(0, weight=1)
    vl = AutoScrollbar(frame, orient="vertical", command=widget.yview)
    vr = AutoScrollbar(frame, orient="vertical", command=widget.yview)
    vl.grid(row=0, column=0, sticky="ns")
    widget.grid(row=0, column=1, sticky="nsew")
    vr.grid(row=0, column=2, sticky="ns")
    widget.configure(yscrollcommand=lambda *a: (vl.set(*a), vr.set(*a)))
    if horizontal:
        hl = AutoScrollbar(frame, orient="horizontal", command=widget.xview)
        widget.configure(xscrollcommand=hl.set)
        hl.grid(row=1, column=1, sticky="ew")
    return frame


def attach_tree_tooltip(tree, app):
    """鼠标悬停在路径/类型/中文解释列时，完整显示被截断的内容。"""
    state = {"win": None, "after": None, "text": ""}
    col_idx = {"#3": 2, "#4": 3, "#7": 6}

    def hide():
        if state["after"]:
            try:
                tree.after_cancel(state["after"])
            except tk.TclError:
                pass
            state["after"] = None
        if state["win"]:
            try:
                state["win"].destroy()
            except tk.TclError:
                pass
            state["win"] = None

    def show(x, y, text):
        hide()
        if not text:
            return
        C = app.C
        w = tk.Toplevel(tree)
        w.wm_overrideredirect(True)
        w.wm_geometry(f"+{x + 14}+{y + 18}")
        f = tk.Frame(w, bg=C["SURFACE"], highlightbackground=C["BORDER"],
                     highlightthickness=1, padx=9, pady=7)
        f.pack()
        tk.Label(f, text=text, bg=C["SURFACE"], fg=C["FG"], justify="left",
                 wraplength=540, font=("Microsoft YaHei UI", 9)).pack(anchor="w")
        state["win"] = w

    def on_motion(e):
        row = tree.identify_row(e.y)
        col = tree.identify_column(e.x)
        if not row or col not in col_idx:
            hide()
            return
        vals = tree.item(row, "values")
        idx = col_idx[col]
        text = vals[idx] if idx < len(vals) else ""
        if text == state["text"] and state["win"] is not None:
            return
        state["text"] = text
        if state["after"]:
            try:
                tree.after_cancel(state["after"])
            except tk.TclError:
                pass
        state["after"] = tree.after(300, lambda x=e.x_root, y=e.y_root, t=text: show(x, y, t))

    tree.bind("<Motion>", on_motion, add="+")
    tree.bind("<Leave>", lambda e: hide(), add="+")
    tree.bind("<ButtonPress-1>", lambda e: hide(), add="+")
    tree.bind("<Button-3>", lambda e: hide(), add="+")


# --------------------------------------------------------------------------- #
# GUI
# --------------------------------------------------------------------------- #
def _window_frame_decor(ref_win):
    """测量标准窗口的装饰尺寸：(左边框宽, 上边框高含标题栏, 总宽增量, 总高增量)。

    Tk 的 geometry 坐标对应 Win32 外框，而 winfo_width/rootx 是客户区，二者差值
    即标题栏与边框。居中与边界 clamp 都必须按外框计算，否则窗口贴屏幕右下角时
    外框会越界。参考窗口未映射/测量失败时回退 96 DPI 下的保守默认值 (8, 31, 16, 39)。
    """
    default = (8, 31, 16, 39)
    try:
        user32 = ctypes.WinDLL("user32")
        user32.GetParent.restype = ctypes.c_void_p
        user32.GetParent.argtypes = [ctypes.c_void_p]
        user32.GetWindowRect.restype = wintypes.BOOL
        user32.GetWindowRect.argtypes = [ctypes.c_void_p, ctypes.POINTER(wintypes.RECT)]
        hwnd = ref_win.winfo_id()
        wrapper = user32.GetParent(hwnd)
        target = wrapper if wrapper else hwnd
        rect = wintypes.RECT()
        if not user32.GetWindowRect(target, ctypes.byref(rect)):
            return default
        outer_w = int(rect.right - rect.left)
        outer_h = int(rect.bottom - rect.top)
        cw = int(ref_win.winfo_width())
        ch = int(ref_win.winfo_height())
        if cw <= 1 or ch <= 1 or outer_w <= cw or outer_h <= ch:
            return default
        dx = outer_w - cw
        dy = outer_h - ch
        left = int(ref_win.winfo_rootx()) - int(rect.left)
        top = int(ref_win.winfo_rooty()) - int(rect.top)
        if not (0 <= left <= dx and 0 <= top <= dy):
            return default
        return (left, top, dx, dy)
    except Exception:
        return default


def center_window(win, parent=None, width=None, height=None):
    """把窗口居中到父窗口（主窗口）中心，父窗口不可用时回退屏幕居中。

    位置与边界均按 Win32 外框（含标题栏与边框）计算：内容（客户区）中心与主窗口
    客户区中心对齐，外框保证完整落在屏幕内（x/y ≥ 0，x+外框宽 ≤ 屏宽，
    y+外框高 ≤ 屏高）。只计算坐标后一次性 geometry 定位（不在定位前强制刷新
    界面），窗口首次显示即处于目标位置，无闪烁。返回外框左上角与客户区尺寸
    (x, y, w, h)；Tk 出错时返回 None。
    """
    try:
        w = int(width or 0)
        h = int(height or 0)
        if w <= 0 or h <= 0:
            win.update_idletasks()
            w = int(width or win.winfo_reqwidth())
            h = int(height or win.winfo_reqheight())
        w = max(w, 1)
        h = max(h, 1)
        sw = max(int(win.winfo_screenwidth()), 1)
        sh = max(int(win.winfo_screenheight()), 1)
        cx = sw // 2
        cy = sh // 2
        ref = None
        if parent is not None:
            try:
                if parent.winfo_exists() and parent.winfo_viewable():
                    pw = int(parent.winfo_width())
                    ph = int(parent.winfo_height())
                    px = int(parent.winfo_rootx())
                    py = int(parent.winfo_rooty())
                    # 最小化的窗口在 Windows 上位于 -32000 附近，视为不可用回退屏幕居中
                    if pw > 1 and ph > 1 and px > -10000 and py > -10000:
                        cx = px + pw // 2
                        cy = py + ph // 2
                        ref = parent
            except tk.TclError:
                pass
        left, top, dx, dy = _window_frame_decor(ref if ref is not None else win)
        outer_w = w + dx
        outer_h = h + dy
        # 让客户区中心落在 (cx, cy)：外框左上角需扣除左边框与标题栏高度
        x = cx - w // 2 - left
        y = cy - h // 2 - top
        # 按外框尺寸 clamp：外框不超出屏幕、坐标不为负
        x = max(0, min(x, max(0, sw - outer_w)))
        y = max(0, min(y, max(0, sh - outer_h)))
        win.geometry(f"{w}x{h}+{x}+{y}")
        return (x, y, w, h)
    except tk.TclError:
        return None


class App:
    def __init__(self, root):
        self.root = root
        self.root.title(f"{APP_TITLE} v{APP_VERSION}")
        self.root.geometry("1440x980")
        self.root.minsize(1180, 780)
        self._closing = False
        self._after_ids = set()
        self._poll_id = None

        self.mode = "light"
        self.C = THEMES[self.mode]
        self._themed = []
        self.detail_windows = []
        self.preset_btns = {}

        self.items = []
        self.by_key = {}
        self.q = queue.Queue()
        self.scanning = False
        self.cleaning = False
        self.running_procs = {}
        self._update_busy = False
        self._skipped_tag = load_skipped_tag()
        self.history = load_clean_history()

        self.apply_theme()
        self._build()
        center_window(self.root, None, 1440, 980)
        self._poll()
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
        self._after(1800, lambda: self._check_update(False))

    # -------- 关闭与 after 调度（避免销毁后触发 TclError） -------- #
    def _after(self, delay, func):
        """登记 after 回调 id；关闭中不再调度，回调触发时自动注销登记。"""
        if self._closing:
            return None
        holder = {}

        def runner():
            self._after_ids.discard(holder.get("id"))
            if self._closing:
                return
            func()

        try:
            aid = self.root.after(int(delay), runner)
        except tk.TclError:
            return None
        holder["id"] = aid
        self._after_ids.add(aid)
        return aid

    def shutdown(self):
        """干净退出主程序：注销全部 after 回调并销毁 root，退出后不再触发 TclError。"""
        if self._closing:
            return
        self._closing = True
        for aid in list(self._after_ids):
            try:
                self.root.after_cancel(aid)
            except Exception:
                pass
        self._after_ids.clear()
        self._poll_id = None
        try:
            self.root.quit()
        except Exception:
            pass
        try:
            self.root.destroy()
        except Exception:
            pass

    # -------- 主题与通用组件 -------- #
    def _color(self, key):
        return self.C.get(key, key)

    def _reg(self, widget, **opts):
        self._themed.append((widget, opts))
        return widget

    def apply_theme(self):
        C = THEMES[self.mode]
        self.C = C
        self.root.configure(bg=C["BG"])
        st = ttk.Style(self.root)
        st.theme_use("clam")
        st.configure(".", background=C["BG"], foreground=C["FG"], borderwidth=0,
                     font=("Microsoft YaHei UI", 10))
        st.configure("TFrame", background=C["BG"])
        st.configure("Card.TFrame", background=C["SURFACE"], relief="flat")
        st.configure("TLabel", background=C["BG"], foreground=C["FG"])
        st.configure("Card.TLabel", background=C["SURFACE"], foreground=C["FG"])
        st.configure("Muted.TLabel", background=C["BG"], foreground=C["MUTED"])
        st.configure("CardMuted.TLabel", background=C["SURFACE"], foreground=C["MUTED"])
        st.configure("Header.TLabel", background=C["BG"], foreground=C["FG"],
                     font=("Microsoft YaHei UI", 18, "bold"))
        st.configure("TCheckbutton", background=C["SURFACE"], foreground=C["FG"],
                     focuscolor=C["SURFACE"], indicatorcolor=C["SURFACE2"])
        st.map("TCheckbutton", background=[("active", C["SURFACE"])],
               indicatorcolor=[("selected", C["ACCENT"]), ("disabled", C["BORDER"])])
        st.configure("Target.TCheckbutton", background=C["SURFACE"], foreground=C["FG"],
                     focuscolor=C["SURFACE"], indicatorcolor=C["SURFACE2"],
                     font=("Microsoft YaHei UI", 11, "bold"))
        st.map("Target.TCheckbutton", background=[("active", C["SURFACE"])],
               indicatorcolor=[("selected", C["ACCENT"]), ("disabled", C["BORDER"])])
        st.configure("Treeview", background=C["SURFACE2"], fieldbackground=C["SURFACE2"],
                     foreground=C["FG"], rowheight=30, borderwidth=0,
                     font=("Microsoft YaHei UI", 9))
        st.configure("Treeview.Heading", background=C["SURFACE"], foreground=C["MUTED"],
                     font=("Microsoft YaHei UI", 9, "bold"), relief="flat")
        st.map("Treeview.Heading", background=[("active", C["SURFACE2"])])
        st.configure("TProgressbar", background=C["ACCENT"], troughcolor=C["SURFACE2"],
                     borderwidth=0, thickness=8)
        st.configure("TScrollbar", background=C["SURFACE2"], troughcolor=C["SURFACE"],
                     arrowcolor=C["MUTED"], borderwidth=0)

        if hasattr(self, "tree"):
            for tag, key in (("safe", "GREEN"), ("low", "CYAN"),
                             ("medium", "ORANGE"), ("protected", "MUTED")):
                self.tree.tag_configure(tag, foreground=C[key])
            self.tree.tag_configure("sel", background=C["SEL_BG"])
        if hasattr(self, "detail_text"):
            for tag, key in (("muted", "MUTED"), ("green", "GREEN"),
                             ("orange", "ORANGE"), ("red", "RED")):
                self.detail_text.tag_configure(tag, foreground=C[key])
        for w, opts in list(self._themed):
            try:
                if not w.winfo_exists():
                    self._themed.remove((w, opts))
                    continue
                w.configure(**{k: self._color(v) for k, v in opts.items()})
            except tk.TclError:
                self._themed.remove((w, opts))
        if hasattr(self, "switch_canvas"):
            self._draw_switch()
        if hasattr(self, "logo_canvas"):
            self._draw_logo()
        if hasattr(self, "preset_btns"):
            self._highlight_preset_buttons()
        for dw in getattr(self, "detail_windows", []):
            try:
                for tag, key in (("safe", "GREEN"), ("low", "CYAN"),
                                 ("medium", "ORANGE"), ("protected", "MUTED")):
                    dw.tree.tag_configure(tag, foreground=C[key])
                dw.tree.tag_configure("sel", background=C["SEL_BG"])
            except tk.TclError:
                pass

    def _toggle_theme(self):
        self.mode = "light" if self.mode == "dark" else "dark"
        self.apply_theme()

    def _draw_switch(self):
        """圆角日/夜间切换滑块：胶囊描边 + 内轨 + 带光影的圆形滑块。"""
        c = self.switch_canvas
        C = self.C
        c.delete("all")
        on = (self.mode == "light")
        border = C["BORDER"]
        # 圆角外框
        c.create_oval(1, 1, 27, 29, fill=border, outline="")
        c.create_oval(41, 1, 67, 29, fill=border, outline="")
        c.create_rectangle(14, 1, 54, 29, fill=border, outline="")
        # 圆角内轨
        track = C["ACCENT"] if on else C["SWITCH_OFF"]
        c.create_oval(3, 3, 25, 27, fill=track, outline="")
        c.create_oval(43, 3, 65, 27, fill=track, outline="")
        c.create_rectangle(14, 3, 54, 27, fill=track, outline="")
        kx = 53 if on else 15
        c.create_oval(kx - 10, 5, kx + 10, 25, fill=border, outline="")
        c.create_oval(kx - 10, 3, kx + 10, 23, fill=C["WHITE"], outline="")
        c.create_text(kx, 13, text="☀" if on else "☾", fill=track,
                      font=("Segoe UI Symbol", 9, "bold"))
        self.mode_label.configure(text="日间" if on else "夜间")

    _LOGO_GRADIENT_DARK = ("#38e8ff", "#4da3ff", "#a78bfa", "#f472b6", "#fbbf24")
    _LOGO_GRADIENT_LIGHT = ("#0284c7", "#2563eb", "#7c3aed", "#db2777", "#ea580c")
    _LOGO_GRADIENT_HOVER = ("#7ef4ff", "#74bdff", "#cbb0ff", "#ff9ed0", "#ffd97a")
    AUTHOR_URL = "https://aslien.github.io"

    def _make_gradient_text(self, text, font_size=17, bold=True, hover=False):
        """用 Pillow 渲染透明底彩色渐变文字，返回 tk PhotoImage；失败时返回 None。"""
        if not HAS_PIL:
            return None
        scale = 3
        font_file = "msyhbd.ttc" if bold else "msyh.ttc"
        font_path = os.path.join(os.environ.get("WINDIR", r"C:\Windows"), "Fonts", font_file)
        try:
            font = PILImageFont.truetype(font_path, font_size * scale)
        except Exception:
            try:
                font = PILImageFont.load_default(size=font_size * scale)
            except Exception:
                return None
        probe = PILImageDraw.Draw(PILImage.new("L", (8, 8), 0))
        box = probe.textbbox((0, 0), text, font=font)
        pad = 5 * scale
        w = max(1, box[2] - box[0] + pad * 2)
        h = max(1, box[3] - box[1] + pad * 2)
        mask = PILImage.new("L", (w, h), 0)
        PILImageDraw.Draw(mask).text((pad - box[0], pad - box[1]), text,
                                     font=font, fill=255)
        stops = (self._LOGO_GRADIENT_HOVER if hover and self.mode == "dark"
                 else (self._LOGO_GRADIENT_LIGHT if self.mode == "light"
                       else self._LOGO_GRADIENT_DARK))
        colors = [tuple(int(s[i:i + 2], 16) for i in (1, 3, 5)) for s in stops]
        grad = PILImage.new("RGB", (w, h))
        px = grad.load()
        last = max(1, w - 1)
        for x in range(w):
            t = x / last * (len(colors) - 1)
            idx = min(int(t), len(colors) - 2)
            f = t - idx
            rgb = tuple(int(colors[idx][k] + (colors[idx + 1][k] - colors[idx][k]) * f)
                        for k in range(3))
            for y in range(h):
                px[x, y] = rgb
        img = PILImage.new("RGBA", (w, h), (0, 0, 0, 0))
        img.paste(grad, (0, 0), mask)
        img = img.resize((max(1, w // scale), max(1, h // scale)), PILImage.LANCZOS)
        return PILImageTk.PhotoImage(img)

    def _draw_logo(self):
        """主界面右上角「作者：ASlien」彩色渐变徽标，提示点击访问作者主页。"""
        c = self.logo_canvas
        C = self.C
        c.delete("all")
        c.configure(bg=C["BG"])
        hover = getattr(self, "_logo_hover", False)
        bg = C["HOVER"] if hover else C["SURFACE"]
        w, h, r = 214, 40, 12
        c.create_oval(1, 1, 1 + 2 * r, 1 + 2 * r, fill=bg, outline="")
        c.create_oval(w - 1 - 2 * r, 1, w - 1, 1 + 2 * r, fill=bg, outline="")
        c.create_oval(1, h - 1 - 2 * r, 1 + 2 * r, h - 1, fill=bg, outline="")
        c.create_oval(w - 1 - 2 * r, h - 1 - 2 * r, w - 1, h - 1, fill=bg, outline="")
        c.create_rectangle(1 + r, 1, w - 1 - r, h - 1, fill=bg, outline="")
        badge = C["ACCENT"] if hover else C["BORDER"]
        c.create_oval(13, 10, 33, 30, fill=badge, outline="")
        c.create_text(23, 20, text="✦", fill=C["WHITE"],
                      font=("Segoe UI Symbol", 10, "bold"))

        text = "作者：ASlien"
        photo = self._make_gradient_text(text, font_size=17, bold=True, hover=hover)
        if photo is not None:
            self._logo_photo = photo  # 防止被 GC 回收
            c.create_image(40, 0, image=photo, anchor="nw")
        else:
            # 无 Pillow 时退化为逐字渐变色
            stops = (self._LOGO_GRADIENT_HOVER if hover and self.mode == "dark"
                     else (self._LOGO_GRADIENT_LIGHT if self.mode == "light"
                           else self._LOGO_GRADIENT_DARK))
            colors = [tuple(int(s[i:i + 2], 16) for i in (1, 3, 5)) for s in stops]
            for idx, ch in enumerate(text):
                t = idx / max(1, len(text) - 1) * (len(colors) - 1)
                k = min(int(t), len(colors) - 2)
                f = t - k
                rgb = "#%02x%02x%02x" % tuple(
                    int(colors[k][j] + (colors[k + 1][j] - colors[k][j]) * f)
                    for j in range(3))
                c.create_text(45 + idx * 16, 13, text=ch, fill=rgb, anchor="w",
                              font=("Microsoft YaHei UI", 12, "bold"))
        c.create_text(42, 33, text="点击访问作者主页 ↗", anchor="w",
                      fill=C["ACCENT"] if hover else C["MUTED"],
                      font=("Microsoft YaHei UI", 8))

    def _logo_open(self, _event=None):
        webbrowser.open(self.AUTHOR_URL)

    def _logo_hover_set(self, val):
        self._logo_hover = val
        self._draw_logo()

    def _btn(self, parent, text, cmd, bg="SURFACE2", fg="FG", width=None,
             bold=False, padx=14, pady=7):
        f = tkfont.Font(family="Microsoft YaHei UI", size=10,
                        weight="bold" if bold else "normal")
        act_bg = bg if bg in ("ACCENT", "RED") else "HOVER"
        b = tk.Button(parent, text=text, command=cmd,
                      bg=self._color(bg), fg=self._color(fg),
                      activebackground=self._color(act_bg),
                      activeforeground=self._color(fg),
                      relief="flat", bd=0, padx=padx, pady=pady, font=f,
                      cursor="hand2", highlightthickness=0)
        if width:
            b.configure(width=width)
        return self._reg(b, bg=bg, fg=fg, activebackground=act_bg, activeforeground=fg)

    def _tooltip_static(self, widget, text):
        tip = {"win": None, "after": None}

        def hide():
            if tip["after"]:
                try:
                    widget.after_cancel(tip["after"])
                except tk.TclError:
                    pass
                tip["after"] = None
            if tip["win"]:
                try:
                    tip["win"].destroy()
                except tk.TclError:
                    pass
                tip["win"] = None

        def show(x, y):
            hide()
            C = self.C
            w = tk.Toplevel(widget)
            w.wm_overrideredirect(True)
            w.wm_geometry(f"+{x + 12}+{y + 20}")
            tk.Label(w, text=text, bg=C["SURFACE"], fg=C["FG"],
                     highlightbackground=C["BORDER"], highlightthickness=1,
                     padx=8, pady=4, font=("Microsoft YaHei UI", 9)).pack()
            tip["win"] = w

        def on_motion(e):
            if tip["win"]:
                return
            hide()
            tip["after"] = widget.after(350, lambda x=e.x_root, y=e.y_root: show(x, y))

        widget.bind("<Motion>", on_motion)
        widget.bind("<Leave>", lambda e: hide(), add="+")

    def _icon_badge(self, parent, target):
        glyph, color = target["icon"]
        c = tk.Canvas(parent, width=22, height=22, bd=0,
                      highlightthickness=0, bg=self._color("SURFACE"))
        c.create_oval(1, 1, 21, 21, fill=color, outline="")
        fs = 7 if len(glyph) > 1 else 9
        c.create_text(11, 11, text=glyph, fill="#ffffff",
                      font=("Microsoft YaHei UI", fs, "bold"))
        return self._reg(c, bg="SURFACE")

    def _build(self):
        C = self.C
        outer = tk.Frame(self.root, bg=C["BG"], padx=16, pady=12)
        self._reg(outer, bg="BG")
        outer.pack(fill="both", expand=True)
        outer.columnconfigure(0, weight=1, minsize=900)
        for r in range(5):
            outer.rowconfigure(r, weight=0)
        outer.rowconfigure(5, weight=4, minsize=160)
        outer.rowconfigure(6, weight=2, minsize=246)

        # 标题栏：左侧强调色条 + 标题，右侧「作者：ASlien」渐变徽标、皮肤滑块与功能按钮
        head = tk.Frame(outer, bg=C["BG"])
        self._reg(head, bg="BG")
        head.grid(row=0, column=0, sticky="ew", pady=(0, 10))

        acc = tk.Canvas(head, width=5, height=32, bd=0, highlightthickness=0, bg=C["BG"])
        self._reg(acc, bg="BG")
        acc.pack(side="left", padx=(0, 10))
        acc.create_rectangle(0, 2, 5, 30, fill=C["ACCENT"], outline="")

        title_col = tk.Frame(head, bg=C["BG"])
        self._reg(title_col, bg="BG")
        title_col.pack(side="left")
        ttk.Label(title_col, text=APP_TITLE, style="Header.TLabel").pack(anchor="w")
        ttk.Label(title_col, text="仅扫描 C 盘智能体缓存与产物 · 白名单识别 · 先备份再入回收站",
                  style="Muted.TLabel").pack(anchor="w")

        # 右上角「作者：ASlien」彩色渐变徽标（悬停提示，点击访问作者主页）
        self.logo_canvas = tk.Canvas(head, width=214, height=40, bd=0,
                                     highlightthickness=0, bg=C["BG"], cursor="hand2")
        self._reg(self.logo_canvas, bg="BG")
        self.logo_canvas.pack(side="right", padx=(0, 2))
        self.logo_canvas.bind("<Button-1>", self._logo_open)
        self.logo_canvas.bind("<Enter>", lambda e: self._logo_hover_set(True))
        self.logo_canvas.bind("<Leave>", lambda e: self._logo_hover_set(False))
        self._tooltip_static(self.logo_canvas, "点击访问作者主页 · https://aslien.github.io")
        self._draw_logo()
        self._btn(head, "检查更新", self._check_update_manual,
                  bg="SURFACE2").pack(side="right", padx=(0, 8))
        self._btn(head, "规则与保护说明", self._show_rules).pack(side="right", padx=(0, 10))
        self._btn(head, "导出扫描报告", self._export_report).pack(side="right", padx=(0, 8))

        sw = tk.Frame(head, bg=C["BG"], padx=4, pady=2)
        self._reg(sw, bg="BG")
        sw.pack(side="right", padx=(0, 10))
        self.mode_label = tk.Label(sw, text="日间", bg=C["BG"], fg=C["MUTED"],
                                   font=("Microsoft YaHei UI", 9, "bold"))
        self._reg(self.mode_label, bg="BG", fg="MUTED")
        self.mode_label.pack(side="left", padx=(0, 6))
        self.switch_canvas = tk.Canvas(sw, width=68, height=30, bd=0,
                                       highlightthickness=0, bg=C["BG"],
                                       cursor="hand2")
        self._reg(self.switch_canvas, bg="BG")
        self.switch_canvas.pack(side="left")
        self.switch_canvas.bind("<Button-1>", lambda e: self._toggle_theme())
        self._draw_switch()

        # 单行加粗大字扫描目标栏（节省纵向空间）
        card = tk.Frame(outer, bg=C["SURFACE"], padx=12, pady=8,
                        highlightbackground=C["BORDER"], highlightthickness=1)
        self._reg(card, bg="SURFACE", highlightbackground="BORDER")
        card.grid(row=1, column=0, sticky="ew")
        self.target_vars = {}
        title_font = tkfont.Font(family="Microsoft YaHei UI", size=12, weight="bold")
        ttk.Label(card, text="扫描目标", font=title_font,
                  foreground=C["ACCENT"], background=C["SURFACE"]).pack(side="left", padx=(0, 10))
        self._reg(card.winfo_children()[-1], background="SURFACE", foreground="ACCENT")
        sep = tk.Frame(card, bg=C["BORDER"], width=1, height=24)
        self._reg(sep, bg="BORDER")
        sep.pack(side="left", fill="y", padx=(0, 10))

        cells = tk.Frame(card, bg=C["SURFACE"])
        self._reg(cells, bg="SURFACE")
        cells.pack(side="left", fill="x", expand=True)
        cols = 6 if len(TARGETS) > 10 else len(TARGETS)
        for i, t in enumerate(TARGETS):
            row, col = divmod(i, cols)
            cell = tk.Frame(cells, bg=C["SURFACE"])
            self._reg(cell, bg="SURFACE")
            cell.grid(row=row, column=col, sticky="w", padx=(0, 6), pady=(0, 2))
            cells.columnconfigure(col, weight=1)
            cells.rowconfigure(row, weight=1)
            v = tk.BooleanVar(value=True)
            self.target_vars[t["id"]] = v
            self._icon_badge(cell, t).pack(side="left", padx=(0, 5))
            cb = ttk.Checkbutton(cell, text=t["short"], variable=v, style="Target.TCheckbutton")
            cb.pack(side="left")
            self._tooltip_static(cb, t["name"])

        self._btn(card, "全选", lambda: self._set_all_targets(True), width=5).pack(side="right", padx=(4, 0))
        self._btn(card, "取消", lambda: self._set_all_targets(False), width=5).pack(side="right", padx=(0, 4))

        # 扫描操作条
        bar = tk.Frame(outer, bg=C["BG"])
        self._reg(bar, bg="BG")
        bar.grid(row=2, column=0, sticky="ew", pady=8)
        self.scan_btn = self._btn(bar, "开始扫描", self._start_scan,
                                  bg="ACCENT", fg="BTN_ACTIVE_FG", bold=True)
        self.scan_btn.pack(side="left")
        self.prog = ttk.Progressbar(bar, mode="determinate", maximum=100)
        self.prog.pack(side="left", fill="x", expand=True, padx=14)
        self.status = ttk.Label(bar, text="就绪：点击「开始扫描」查看 C 盘占用（扫描不会修改任何文件）",
                                style="Muted.TLabel")
        self.status.pack(side="right")

        # 运行进程警告
        self.warn_frame = tk.Frame(outer, bg=C["WARN_BG"], padx=12, pady=7)
        self._reg(self.warn_frame, bg="WARN_BG")
        self.warn_label = tk.Label(self.warn_frame, bg=C["WARN_BG"], fg=C["WARN_FG"],
                                   justify="left", font=("Microsoft YaHei UI", 9), anchor="w")
        self._reg(self.warn_label, bg="WARN_BG", fg="WARN_FG")
        self.warn_label.pack(fill="x")

        # 汇总卡片（新增「智能体产物占用」，点击弹出对应明细窗口，可直接清理）
        sumf = tk.Frame(outer, bg=C["BG"])
        self._reg(sumf, bg="BG")
        sumf.grid(row=4, column=0, sticky="ew", pady=(0, 8))
        self.sum_labels = {}
        card_defs = [
            ("total", "扫描到总占用", "FG", "全部扫描项目", {"safe", "low", "medium", "protected"}, True, None),
            ("cleanable", "可安全清理", "GREEN", "可安全清理明细（安全 + 低影响）", {"safe", "low"}, True, None),
            ("artifacts", "智能体产物占用", "CYAN", "智能体产物占用明细", None, True, "artifacts"),
            ("caution", "需谨慎（中影响）", "ORANGE", "需谨慎明细（中影响）", {"medium"}, True, None),
            ("protected", "受保护（禁止清理）", "RED", "受保护项目（禁止清理）", {"protected"}, False, None),
        ]
        for idx, (key, title, color, win_title, impacts, allow_clean, tid) in enumerate(card_defs):
            sumf.columnconfigure(idx, weight=1, uniform="sumcard")
            c = tk.Frame(sumf, bg=C["SURFACE"], padx=12, pady=8, cursor="hand2")
            self._reg(c, bg="SURFACE")
            c.grid(row=0, column=idx, sticky="nsew", padx=(0, 8))
            t1 = ttk.Label(c, text=title, style="CardMuted.TLabel")
            t1.pack(anchor="w")
            l = tk.Label(c, text="--", bg=C["SURFACE"], fg=C[color], anchor="w",
                         font=("Microsoft YaHei UI", 15, "bold"))
            self._reg(l, bg="SURFACE", fg=color)
            l.pack(anchor="w", pady=(3, 0))
            t2 = ttk.Label(c, text="点击查看明细 →", style="CardMuted.TLabel")
            t2.pack(anchor="w")
            cmd = lambda wt=win_title, im=impacts, ac=allow_clean, t=tid: self._open_detail(wt, im, ac, t)
            for w in (c, t1, l, t2):
                w.bind("<Button-1>", lambda e, fn=cmd: fn())
                w.bind("<Enter>", lambda e, ww=c: ww.configure(bg=self._color("HOVER")))
                w.bind("<Leave>", lambda e, ww=c: ww.configure(bg=self._color("SURFACE")))
            self.sum_labels[key] = l

        # 结果表格
        tree_card = tk.Frame(outer, bg=C["SURFACE"], padx=10, pady=8)
        self._reg(tree_card, bg="SURFACE")
        tree_card.grid(row=5, column=0, sticky="nsew", pady=(0, 8))
        tree_card.columnconfigure(0, weight=1)
        tree_card.rowconfigure(0, weight=1)
        tree_card.grid_propagate(False)
        sf = tk.Frame(tree_card, bg=C["SURFACE"])
        self._reg(sf, bg="SURFACE")
        sf.grid(row=0, column=0, sticky="nsew")
        sf.columnconfigure(1, weight=1)
        sf.rowconfigure(0, weight=1)
        sf.grid_propagate(False)
        cols = ("sel", "app", "path", "type", "size", "impact", "note")
        self.tree = ttk.Treeview(sf, columns=cols, show="headings", selectmode="extended")
        headings = {
            "sel": ("选", 42), "app": ("所属智能体", 140), "path": ("路径（C 盘，可拖动表头调宽）", 680),
            "type": ("占用类型", 140), "size": ("占用大小", 105),
            "impact": ("影响程度", 90), "note": ("清理影响说明", 320),
        }
        for col in cols:
            self.tree.heading(col, text=headings[col][0],
                              command=lambda c2=col: self._sort(c2))
            self.tree.column(col, width=headings[col][1], anchor="w", stretch=False)
        self.tree.tag_configure("sel", background=C["SEL_BG"])
        attach_scrollbars(self.tree, sf, horizontal=True)
        enable_tree_column_resize(self.tree)
        attach_tree_tooltip(self.tree, self)
        self.tree.bind("<Button-1>", self._on_tree_click)
        self.tree.bind("<<TreeviewSelect>>", self._on_tree_select)
        self.tree.bind("<Button-3>", lambda e: self._on_right_click(e, self.tree, self.by_key))

        # 底部：详情 + 备份区（左，随窗口缩放） + 快速选择与清理（右，固定最小宽度不被遮挡）
        bot = tk.Frame(outer, bg=C["BG"])
        self._reg(bot, bg="BG")
        self.bot = bot
        bot.grid(row=6, column=0, sticky="nsew")
        bot.columnconfigure(0, weight=1, minsize=300)
        bot.columnconfigure(1, weight=0, minsize=225)
        bot.rowconfigure(0, weight=1)
        bot.grid_propagate(False)

        left_col = tk.Frame(bot, bg=C["BG"])
        self._reg(left_col, bg="BG")
        left_col.grid(row=0, column=0, sticky="nsew")
        left_col.columnconfigure(0, weight=1)
        left_col.rowconfigure(0, weight=1, minsize=70)
        left_col.rowconfigure(1, weight=1, minsize=110)
        left_col.grid_propagate(False)

        detail = tk.Frame(left_col, bg=C["SURFACE"], padx=12, pady=8)
        self._reg(detail, bg="SURFACE")
        detail.grid(row=0, column=0, sticky="nsew")
        detail.columnconfigure(0, weight=1)
        detail.rowconfigure(1, weight=1)
        detail.grid_propagate(False)
        ttk.Label(detail, text="选中项详情（右键任意路径可打开文件夹，悬停中文解释可看全文）",
                  style="Card.TLabel").grid(row=0, column=0, sticky="w")
        self.detail_text = tk.Text(detail, bg=C["SURFACE"], fg=C["FG"], relief="flat", height=4,
                                   font=("Microsoft YaHei UI", 9), wrap="word",
                                   highlightthickness=0, state="disabled")
        self._reg(self.detail_text, bg="SURFACE", fg="FG")
        self.detail_text.grid(row=1, column=0, sticky="nsew", pady=(6, 0))

        # 左下角备份区：列出每次清理生成的备份，支持查看/恢复/删除
        bk = tk.Frame(left_col, bg=C["SURFACE"], padx=12, pady=8)
        self._reg(bk, bg="SURFACE")
        bk.grid(row=1, column=0, sticky="nsew", pady=(8, 0))
        bk.columnconfigure(0, weight=1)
        bk.rowconfigure(1, weight=1)
        bk.grid_propagate(False)
        bk_hdr = tk.Frame(bk, bg=C["SURFACE"])
        self._reg(bk_hdr, bg="SURFACE")
        bk_hdr.grid(row=0, column=0, sticky="ew", pady=(0, 6))
        ttk.Label(bk_hdr, text="🗄 备份区（可查看 / 恢复 / 删除某次清理的备份）",
                  style="Card.TLabel").pack(side="left")
        self.backup_status = ttk.Label(bk_hdr, text="", style="CardMuted.TLabel")
        self.backup_status.pack(side="left", padx=(12, 0))
        self._btn(bk_hdr, "刷新", self._refresh_backups, width=6).pack(side="right")

        bk_body = tk.Frame(bk, bg=C["SURFACE"])
        self._reg(bk_body, bg="SURFACE")
        bk_body.grid(row=1, column=0, sticky="nsew")
        bk_body.columnconfigure(0, weight=1)
        bk_body.rowconfigure(0, weight=1)
        bk_body.grid_propagate(False)
        bsf = tk.Frame(bk_body, bg=C["SURFACE"])
        self._reg(bsf, bg="SURFACE")
        bsf.grid(row=0, column=0, sticky="nsew")
        bsf.columnconfigure(1, weight=1)
        bsf.rowconfigure(0, weight=1)
        bsf.grid_propagate(False)
        self.backup_tree = ttk.Treeview(bsf, height=4,
                                        columns=("time", "count", "size", "path"),
                                        show="headings", selectmode="browse")
        for col, text, width in (("time", "备份时间", 160), ("count", "项数", 70),
                                 ("size", "备份大小", 100), ("path", "备份目录", 520)):
            self.backup_tree.heading(col, text=text)
            self.backup_tree.column(col, width=width, anchor="w", stretch=False)
        attach_scrollbars(self.backup_tree, bsf, horizontal=True)
        enable_tree_column_resize(self.backup_tree)
        attach_tree_tooltip(self.backup_tree, self)
        bk_btns = tk.Frame(bk_body, bg=C["SURFACE"])
        self._reg(bk_btns, bg="SURFACE")
        bk_btns.grid(row=0, column=1, sticky="ns", padx=(8, 0))
        self._btn(bk_btns, "查看内容", self._view_backup, width=8, padx=8).pack(pady=(0, 4))
        self._btn(bk_btns, "恢复此次", self._restore_backup,
                  bg="ACCENT", fg="BTN_ACTIVE_FG", bold=True, width=8, padx=8).pack(pady=(0, 4))
        self._btn(bk_btns, "删除此次", self._delete_backup,
                  bg="RED", fg="WHITE", width=8, padx=8).pack()

        actions = tk.Frame(bot, bg=C["SURFACE"], padx=10, pady=8)
        self._reg(actions, bg="SURFACE")
        self.actions = actions
        actions.grid(row=0, column=1, sticky="nsew")
        actions.columnconfigure(0, weight=1)
        actions.grid_propagate(False)
        ttk.Label(actions, text="快速选择", style="Card.TLabel").pack(anchor="w")
        row1 = tk.Frame(actions, bg=C["SURFACE"])
        self._reg(row1, bg="SURFACE")
        self.row1 = row1
        row1.pack(fill="x", pady=(6, 4))
        row2 = tk.Frame(actions, bg=C["SURFACE"])
        self._reg(row2, bg="SURFACE")
        self.row2 = row2
        row2.pack(fill="x", pady=(0, 6))
        for key, text, row in [
            ("all", "全选", row1), ("safe", "仅安全缓存", row1),
            ("safe_low", "安全+日志", row1), ("medium", "仅需谨慎", row2),
            ("none", "取消全选", row2),
        ]:
            b = self._btn(row, text, lambda k=key: self._quick_select(k),
                          width=8, padx=7, pady=6)
            b.configure(highlightthickness=1, highlightbackground=C["SURFACE"])
            self._reg(b, highlightbackground="SURFACE")
            b.pack(side="left", padx=(0, 4))
            self.preset_btns[key] = b
        self.sel_label = ttk.Label(actions, text="已选 0 项 · 0 B", style="CardMuted.TLabel")
        self.sel_label.pack(anchor="w", pady=(2, 6))
        self.clean_btn = self._btn(actions, "一键清理所选", self._start_clean,
                                   bg="RED", fg="WHITE", bold=True)
        self.clean_btn.pack(fill="x")
        self.history_btn = self._btn(actions, "清理记录和大小", self._show_clean_history,
                                     bg="SURFACE2", fg="ACCENT", bold=True)
        self.history_btn.pack(fill="x", pady=(5, 0))
        self._update_history_btn()
        ttk.Label(actions, text="清理前可创建备份 + 送入回收站，可在左下角备份区还原",
                  style="CardMuted.TLabel").pack(anchor="w", pady=(5, 0))
        self._refresh_backups()

    # --------------------------- 扫描 --------------------------- #
    def _set_all_targets(self, val):
        for v in self.target_vars.values():
            v.set(val)

    def _start_scan(self):
        if self.scanning or self.cleaning:
            return
        chosen = [t for t in TARGETS if self.target_vars[t["id"]].get()]
        if not chosen:
            messagebox.showwarning("未选择目标", "请至少勾选一个智能体扫描目标。", parent=self.root)
            return
        self.scanning = True
        self.scan_btn.configure(state="disabled", text="扫描中...")
        self.clean_btn.configure(state="disabled")
        self._clear_tree()
        self.items = []
        self.by_key = {}
        self.prog["value"] = 0
        self.status.configure(text="正在只读扫描，不会修改任何文件...")
        self.running_procs = get_running_targets()
        threading.Thread(target=self._scan_worker, args=(chosen,), daemon=True).start()

    def _scan_worker(self, chosen):
        found = []
        stats_cache = {}
        seen_dirs = {}
        seen_keys = set()
        # 先扫产物目标，使重叠路径优先归属「智能体产物目录」
        ordered = sorted(chosen, key=lambda t: t["id"] != "artifacts")
        n_targets = max(len(ordered), 1)
        target_budget = max(MIN_ENTRIES_PER_TARGET, MAX_ENTRIES_PER_SCAN // n_targets)
        total_roots = sum(len(t["roots"]) for t in ordered)
        done_roots = 0
        for t in ordered:
            roots = t["roots"]
            budget_left = target_budget
            for idx, (pattern, depth) in enumerate(roots):
                root = expand_path(pattern)
                done_roots += 1
                self.q.put(("progress", int(done_roots / total_roots * 55),
                            f"扫描 {t['name']}：{root}"))
                if budget_left <= 0:
                    continue
                if not os.path.isdir(root) or is_reparse(root):
                    continue
                # 按目标/根公平分配预算，未使用的配额自动结转给后续根
                slots_left = len(roots) - idx
                root_cap = max(1, budget_left // slots_left)
                before = len(found)
                self._walk(root, root, t, 0, depth, found,
                           limit=before + root_cap, stats_cache=stats_cache,
                           seen_dirs=seen_dirs, seen_keys=seen_keys)
                budget_left -= len(found) - before
        # 主扫描完成后，对已核验的小型缓存容器用独立配额补扫内部白名单子项；
        # 不占用各目标/根的公平预算，seen_keys 保证全局不重复入列
        targeted_seen = {}
        target_by_id = {t["id"]: t for t in ordered}
        for it in list(found):
            if it.is_dir and os.path.normcase(it.path).casefold() in TARGETED_EXPAND_DIRS:
                owner = target_by_id.get(it.target_id, ordered[0])
                self._walk(it.path, it.path, owner, 0, 2, found,
                           limit=len(found) + TARGETED_EXPAND_LIMIT,
                           stats_cache=stats_cache,
                           seen_dirs=targeted_seen, seen_keys=seen_keys)
        self.q.put(("scan_done", found, dict(self.running_procs)))

    def _walk(self, cur, root, target, level, max_depth, found, limit=None,
              stats_cache=None, seen_dirs=None, seen_keys=None):
        if limit is None:
            limit = MAX_ENTRIES_PER_SCAN
        stats_cache = stats_cache if stats_cache is not None else {}
        seen_dirs = seen_dirs if seen_dirs is not None else {}
        seen_keys = seen_keys if seen_keys is not None else set()
        cur_key = _norm_key(cur)
        remaining = max_depth - level
        # 重叠根重复到达同一目录时，若已按更大（或相等）深度枚举过则跳过
        if seen_dirs.get(cur_key, -1) >= remaining:
            return
        if is_reparse(cur):
            return
        completed = True
        try:
            entries = list(os.scandir(cur))
        except OSError:
            return
        for e in entries:
            if len(found) >= limit:
                completed = False
                break
            name = e.name
            try:
                st = e.stat(follow_symlinks=False)
                if e.is_symlink() or (getattr(st, "st_file_attributes", 0) & 0x400):
                    continue  # 跳过重解析点/联接点，绝不跟随到 C 盘外
                is_dir = e.is_dir(follow_symlinks=False)
                path = e.path
            except OSError:
                continue
            key = _norm_key(path)
            if key in seen_keys:
                continue
            cat, impact, reason = classify(path, name, is_dir, [])
            mtime = datetime.datetime.fromtimestamp(st.st_mtime).strftime("%Y-%m-%d %H:%M")
            preview = ""
            truncated = False
            if is_dir:
                # 按路径缓存统计与预览，避免重叠根重复递归；超限显式标注，不静默失真
                size, file_count, truncated, preview = dir_stats_cached(
                    path, stats_cache, max_files=DIR_STATS_MAX_FILES)
                if truncated:
                    reason += "（目录文件数超过统计上限，大小为部分统计）"
            else:
                size, file_count = st.st_size, 1
            seen_keys.add(key)
            found.append(Item(key=key, target_id=target["id"],
                              target_name=target["name"], path=path, name=name,
                              is_dir=is_dir, category=cat, impact=impact, reason=reason,
                              size=size, file_count=file_count, mtime=mtime,
                              preview=preview, truncated=truncated))
            # 命中可清理规则的目录直接作为整体条目展示（其大小已含全部子文件）；
            # 仅对「禁止整体删除但需展开」的容器目录继续深入，避免列表冗余与误删
            can_expand = (impact == "protected") and should_expand_dir(path)
            if is_dir and can_expand and level + 1 < max_depth:
                self._walk(path, root, target, level + 1, max_depth, found,
                           limit=limit, stats_cache=stats_cache,
                           seen_dirs=seen_dirs, seen_keys=seen_keys)
        # 仅完整枚举后才记录已扫描深度；因预算提前中断时允许后续根按更大预算重扫，避免漏扫
        seen_dirs[cur_key] = remaining if completed else -1

    def _clear_tree(self):
        for iid in self.tree.get_children():
            self.tree.delete(iid)

    def _on_scan_done(self, found, running):
        # 过滤掉 0 字节空项，避免噪音；保留所有有内容的条目
        self.items = [it for it in found if it.size > 0 or it.is_dir]
        # 去重（同一路径可能被多个目标定义命中；产物目录优先归属「智能体产物目录」）
        self.items.sort(key=lambda x: (x.target_id != "artifacts",))
        seen = set()
        uniq = []
        for it in self.items:
            if it.key in seen:
                continue
            seen.add(it.key)
            uniq.append(it)
        self.items = uniq
        self.by_key = {it.key: it for it in self.items}
        self.items.sort(key=lambda x: (-{"protected": 0, "medium": 1, "low": 2, "safe": 3}[x.impact], -x.size))
        self._refresh_tree()
        self._update_summary()
        self._quick_select("safe")
        self._show_running_warning(running)
        self.scanning = False
        self.scan_btn.configure(state="normal", text="重新扫描")
        self.clean_btn.configure(state="normal")
        self.prog["value"] = 100
        trunc = sum(1 for it in self.items if it.truncated)
        trunc_note = f"；{trunc} 项超大目录仅作部分统计" if trunc else ""
        self.status.configure(text=f"扫描完成：共 {len(self.items)} 项（只读扫描，未改动文件{trunc_note}）")

    def _app_label(self, it):
        t = next((x for x in TARGETS if x["id"] == it.target_id), None)
        if t:
            return f"{t['icon'][0]} {it.target_name}"
        return it.target_name

    def _refresh_tree(self):
        self._clear_tree()
        for it in self.items:
            mark = "☑" if (it.selected and it.impact != "protected") else ("🔒" if it.impact == "protected" else "☐")
            imp = IMPACT_META[it.impact][0]
            tags = (it.impact, "sel") if (it.selected and it.impact != "protected") else (it.impact,)
            self.tree.insert("", "end", iid=it.key, tags=tags,
                             values=(mark, self._app_label(it), it.path, it.category,
                                     format_size(it.size), imp, it.reason))
        self._update_sel_label()
        self._highlight_preset_buttons()

    def _sort(self, col):
        if not self.items:
            return
        keys = {"size": lambda x: x.size, "impact": lambda x: x.impact,
                "app": lambda x: x.target_name, "type": lambda x: x.category,
                "path": lambda x: x.path, "sel": lambda x: x.selected,
                "note": lambda x: x.reason}
        self.items.sort(key=keys.get(col, lambda x: x.path), reverse=(col == "size"))
        self._refresh_tree()

    def _on_tree_click(self, event):
        if self.tree.identify_column(event.x) != "#1":
            return
        row = self.tree.identify_row(event.y)
        if not row or row not in self.by_key:
            return
        it = self.by_key[row]
        if it.impact == "protected":
            messagebox.showinfo("受保护项目", f"该项为「{it.category}」，禁止清理。\n\n原因：{it.reason}",
                                parent=self.root)
            return "break"
        it.selected = not it.selected
        self._refresh_tree()
        return "break"

    # -------- 右键菜单 / 路径操作 -------- #
    def _on_right_click(self, event, tree, by_key, on_toggle=None):
        row = tree.identify_row(event.y)
        if not row or row not in by_key:
            return
        tree.selection_set(row)
        it = by_key[row]
        C = self.C
        m = tk.Menu(self.root, tearoff=0, bg=C["SURFACE"], fg=C["FG"],
                    activebackground=C["ACTIVE_BG"], activeforeground=C["FG"],
                    bd=1, relief="flat", font=("Microsoft YaHei UI", 9))
        m.add_command(label="📂  打开所在文件夹", command=lambda p=it.path: self._open_path(p))
        m.add_command(label="📋  复制完整路径", command=lambda p=it.path: self._copy_path(p))
        if it.impact != "protected" and on_toggle:
            m.add_separator()
            m.add_command(label=("☑  取消勾选" if it.selected else "☐  勾选此项"),
                          command=lambda x=it: on_toggle(x))
        try:
            m.tk_popup(event.x_root, event.y_root)
        finally:
            m.grab_release()

    def _open_path(self, path):
        try:
            if os.path.isdir(path):
                os.startfile(path)
            elif os.path.isfile(path):
                subprocess.Popen(["explorer", "/select,", path])
            else:
                messagebox.showwarning("路径不存在", f"该路径已不存在：\n{path}", parent=self.root)
        except Exception as e:
            messagebox.showerror("打开失败", f"无法打开路径：\n{path}\n\n{e}", parent=self.root)

    def _copy_path(self, path):
        self.root.clipboard_clear()
        self.root.clipboard_append(path)
        self.root.update()

    def _highlight_preset_buttons(self):
        cur = {it.impact for it in self.items if it.selected and it.impact != "protected"}
        C = self.C
        for key, b in self.preset_btns.items():
            try:
                active = (cur == PRESETS[key])
                b.configure(bg=C["ACTIVE_BG"] if active else C["SURFACE2"],
                            fg=C["ACCENT"] if active else C["FG"],
                            highlightbackground=C["ACCENT"] if active else C["SURFACE"])
            except tk.TclError:
                pass

    def _open_detail(self, title, impacts, allow_clean=True, target_id=None):
        return DetailWindow(self, title, impacts, allow_clean, target_id)

    def _sync_from_detail(self):
        self._refresh_tree()

    def _on_tree_select(self, _event):
        sel = self.tree.selection()
        if not sel or sel[0] not in self.by_key:
            return
        it = self.by_key[sel[0]]
        lvl, color, _ = IMPACT_META[it.impact]
        txt = self.detail_text
        txt.configure(state="normal")
        txt.delete("1.0", "end")
        txt.insert("end", "路径：", ("muted",))
        txt.insert("end", it.path + "\n")
        txt.insert("end", "所属智能体：", ("muted",))
        txt.insert("end", f"{it.target_name}    ")
        txt.insert("end", "占用：", ("muted",))
        txt.insert("end", f"{format_size(it.size)}（{it.file_count} 个文件）    ")
        txt.insert("end", "修改时间：", ("muted",))
        txt.insert("end", it.mtime + "\n")
        txt.insert("end", "占用类型：", ("muted",))
        txt.insert("end", f"{it.category}    ")
        txt.insert("end", "影响程度：", ("muted",))
        txt.insert("end", lvl + "\n", (it.impact if it.impact != "safe" else "green",))
        txt.insert("end", "对运行的影响：", ("muted",))
        txt.insert("end", it.reason + "\n")
        if it.preview:
            txt.insert("end", "目录内容示例：", ("muted",))
            txt.insert("end", it.preview + "\n")
        txt.configure(state="disabled")

    def _quick_select(self, preset_key):
        allowed = PRESETS[preset_key]
        for it in self.items:
            it.selected = (it.impact in allowed)
        self._refresh_tree()

    def _update_sel_label(self):
        sel = [it for it in self.items if it.selected and it.impact != "protected"]
        sel, _ = prune_covered_items(sel)
        n = len(sel)
        sz = sum(it.size for it in sel)
        self.sel_label.configure(text=f"已选 {n} 项 · {format_size(sz)}")

    def _update_summary(self):
        # 口径：按路径区间去重，仅统计叶子条目（无后代出现在列表中）；
        # 单条展示大小不变，卡片大小为不重叠的占用并集，避免容器与子项重复计数。
        eff = effective_summary_items(self.items)
        total = sum(it.size for it in eff)
        clean = sum(it.size for it in eff if it.impact in ("safe", "low"))
        artifacts = sum(it.size for it in eff if it.target_id == "artifacts")
        caution = sum(it.size for it in eff if it.impact == "medium")
        prot = sum(it.size for it in eff if it.impact == "protected")
        self.sum_labels["total"].configure(text=format_size(total))
        self.sum_labels["cleanable"].configure(text=format_size(clean))
        self.sum_labels["artifacts"].configure(text=format_size(artifacts))
        self.sum_labels["caution"].configure(text=format_size(caution))
        self.sum_labels["protected"].configure(text=format_size(prot))

    def _show_running_warning(self, running):
        names = []
        for tid, procs in running.items():
            t = next((x for x in TARGETS if x["id"] == tid), None)
            if t:
                names.append(f"{t['name']}({', '.join(procs)})")
        if names:
            self.warn_frame.grid(row=3, column=0, sticky="ew", pady=(0, 8))
            self.warn_label.configure(
                text="⚠ 检测到以下程序正在运行：" + "、".join(names) +
                "。运行时清理缓存可能被占用或立即重建，建议先退出对应程序再清理；"
                "被占用的条目会自动跳过，不会影响程序运行。")
        else:
            self.warn_frame.grid_forget()

    # --------------------------- 清理历史 --------------------------- #
    def _update_history_btn(self):
        total = sum(int(r.get("size", 0)) for r in self.history)
        self.history_btn.configure(
            text=f"📊 清理记录和大小（{len(self.history)} 次 · {format_size(total)}）")

    def _append_clean_history(self, ok_list, fail_list, backup_root, do_backup, freed):
        self.history.append({
            "time": datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "size": freed,
            "count": len(ok_list),
            "failed": len(fail_list),
            "backup": backup_root if do_backup else "",
            "items": [{"path": it.path, "name": it.name, "target_name": it.target_name,
                       "category": it.category, "size": it.size, "impact": it.impact}
                      for it in ok_list],
            "failed_items": [{"path": it.path, "name": it.name, "target_name": it.target_name,
                              "category": it.category, "size": it.size,
                              "reason": analyze_failure(msg, it.path)}
                             for it, msg in fail_list],
        })
        save_clean_history(self.history)
        self._update_history_btn()

    def _show_clean_history(self):
        CleanHistoryWindow(self)

    # --------------------------- 备份区 --------------------------- #
    @staticmethod
    def _backup_root():
        return os.path.join(os.path.expanduser("~"), "AgentCacheCleaner_Backup")

    @staticmethod
    def _load_manifest(session_dir):
        if not os.path.isdir(session_dir):
            return []
        p = os.path.join(session_dir, "manifest.json")
        if os.path.isfile(p):
            try:
                with open(p, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict) and isinstance(data.get("items"), list):
                    return data["items"]
            except Exception:
                pass
        # 兼容无清单的旧备份：按文件逐条反推原路径
        out = []
        for tid in os.listdir(session_dir):
            tdir = os.path.join(session_dir, tid)
            if not os.path.isdir(tdir):
                continue
            for drive in os.listdir(tdir):
                ddir = os.path.join(tdir, drive)
                if not os.path.isdir(ddir):
                    continue
                stack = [ddir]
                while stack:
                    cur = stack.pop()
                    try:
                        entries = list(os.scandir(cur))
                    except OSError:
                        continue
                    for e in entries:
                        try:
                            if e.is_dir(follow_symlinks=False):
                                stack.append(e.path)
                            else:
                                rel = os.path.relpath(e.path, ddir)
                                out.append({"path": drive + "\\" + rel, "target_id": tid,
                                            "target_name": tid, "category": "备份文件",
                                            "backup_rel": os.path.relpath(e.path, session_dir),
                                            "is_dir": False, "size": e.stat().st_size})
                        except OSError:
                            continue
        return out

    def _refresh_backups(self):
        try:
            for iid in self.backup_tree.get_children():
                self.backup_tree.delete(iid)
        except tk.TclError:
            return
        root = self._backup_root()
        sessions = []
        if os.path.isdir(root):
            for e in os.scandir(root):
                if not e.is_dir():
                    continue
                n = e.name
                if len(n) == 15 and n[8] == "_" and n[:8].isdigit() and n[9:].isdigit():
                    items = self._load_manifest(e.path)
                    total = sum(int(r.get("size", 0)) for r in items)
                    sessions.append((n, len(items), total, e.path))
        sessions.sort(reverse=True)
        for name, count, size, path in sessions:
            self.backup_tree.insert("", "end", iid=name,
                                    values=(name[:4] + "-" + name[4:6] + "-" + name[6:8] + " " +
                                            name[9:11] + ":" + name[11:13] + ":" + name[13:15],
                                            str(count), format_size(size), path))
        self.backup_status.configure(
            text=f"共 {len(sessions)} 次备份" + (f" · {format_size(sum(s[2] for s in sessions))}" if sessions else ""))

    def _selected_backup_session(self):
        sel = self.backup_tree.selection()
        if not sel:
            messagebox.showinfo("未选择备份", "请先在备份区选择一次备份记录。", parent=self.root)
            return None
        path = os.path.join(self._backup_root(), sel[0])
        return path if os.path.isdir(path) else None

    def _view_backup(self):
        session = self._selected_backup_session()
        if session:
            BackupDetailWindow(self, session)

    def _restore_backup(self, session_dir=None, records=None):
        if self.cleaning or self.scanning:
            return
        if session_dir is None:
            session_dir = self._selected_backup_session()
            if not session_dir:
                return
        if records is None:
            records = self._load_manifest(session_dir)
        if not records:
            messagebox.showinfo("无可恢复内容", "该备份中没有可恢复的项目。", parent=self.root)
            return
        size = sum(int(r.get("size", 0)) for r in records)
        if not messagebox.askyesno(
            "确认恢复备份",
            "⚠️ 恢复操作会将备份内容写回原来的路径。\n\n"
            f"备份批次：{os.path.basename(session_dir)}\n"
            f"恢复项目：{len(records)} 项，约 {format_size(size)}\n"
            "安全策略：若原位置已存在同名文件/目录，将跳过而不覆盖；\n"
            "          仅恢复到已登记的智能体目录范围内，遇错立即停止。\n\n"
            "确认开始恢复吗？", parent=self.root):
            return
        self.status.configure(text=f"正在恢复 {os.path.basename(session_dir)} 的备份...")
        threading.Thread(target=self._restore_worker,
                         args=(session_dir, list(records)), daemon=True).start()

    def _restore_worker(self, session_dir, records):
        ok, skipped, fails = [], [], []
        try:
            for start in range(0, len(records), BATCH_SIZE):
                batch = records[start:start + BATCH_SIZE]
                for idx, rec in enumerate(batch, 1):
                    orig = rec.get("path", "")
                    bak = os.path.join(session_dir, rec.get("backup_rel", ""))
                    self.q.put(("backup_msg", f"恢复 ({start + idx}/{len(records)}) {os.path.basename(orig)}"))
                    try:
                        folded = os.path.normcase(os.path.abspath(orig)).casefold()
                        if folded in NEVER_DELETE_SET or not any(is_within(folded, r) for r in TARGET_ROOT_SET):
                            fails.append((orig, "原路径不在允许恢复范围内"))
                            continue
                        if not os.path.exists(bak):
                            fails.append((orig, "备份内容不存在"))
                            continue
                        if os.path.lexists(orig):
                            skipped.append((orig, "原位置已存在，未覆盖"))
                            continue
                        os.makedirs(os.path.dirname(orig), exist_ok=True)
                        if rec.get("is_dir"):
                            shutil.copytree(bak, orig, symlinks=False)
                        else:
                            shutil.copy2(bak, orig)
                        if os.path.exists(orig):
                            ok.append(orig)
                        else:
                            fails.append((orig, "恢复后校验失败"))
                    except Exception as e:
                        fails.append((orig, str(e)))
                if any(f[0] in {r.get("path", "") for r in batch} for f in fails):
                    break
        finally:
            log_dir = self._backup_root()
            try:
                os.makedirs(log_dir, exist_ok=True)
                lp = os.path.join(log_dir, f"恢复日志_{datetime.datetime.now().strftime('%Y%m%d_%H%M%S')}.txt")
                with open(lp, "w", encoding="utf-8") as f:
                    f.write(f"备份恢复日志 {datetime.datetime.now()}\n批次：{session_dir}\n")
                    f.write(f"成功 {len(ok)} / 跳过 {len(skipped)} / 失败 {len(fails)}\n\n=== 成功 ===\n")
                    for p in ok:
                        f.write(p + "\n")
                    if skipped:
                        f.write("\n=== 跳过 ===\n")
                        for p, msg in skipped:
                            f.write(f"{p}\t{msg}\n")
                    if fails:
                        f.write("\n=== 失败 ===\n")
                        for p, msg in fails:
                            f.write(f"{p}\t{msg}\n")
            except OSError:
                lp = ""
            self.q.put(("backup_done", ok, skipped, fails, os.path.basename(session_dir), lp))

    def _on_backup_done(self, ok, skipped, fails, session_name, log_path):
        self.status.configure(text=f"恢复完成：成功 {len(ok)} 项，跳过 {len(skipped)} 项，失败 {len(fails)} 项")
        msg = (f"备份「{session_name}」恢复完成。\n\n"
               f"成功恢复：{len(ok)} 项\n跳过（原位置已存在）：{len(skipped)} 项\n失败：{len(fails)} 项\n"
               + ("\n批次中出现失败，已按安全策略停止后续批次。\n" if fails else "")
               + (f"\n详细日志：{log_path}" if log_path else ""))
        messagebox.showinfo("恢复结果", msg, parent=self.root)
        self._refresh_backups()
        if not self.scanning and not self.cleaning:
            self._start_scan()

    def _delete_backup(self):
        session = self._selected_backup_session()
        if not session:
            return
        items = self._load_manifest(session)
        size = sum(int(r.get("size", 0)) for r in items)
        if not messagebox.askyesno(
            "⚠️ 删除备份确认",
            "⚠️ 此操作非常危险，可能导致不可逆的数据丢失！\n\n"
            f"将删除备份批次：{os.path.basename(session)}\n"
            f"包含 {len(items)} 项，约 {format_size(size)}\n"
            f"完整路径：{session}\n\n"
            "删除后该次清理的内容将无法通过本工具恢复。\n"
            "（备份目录会移入 Windows 回收站，仍可从回收站找回）\n\n"
            "确认删除吗？", parent=self.root):
            return
        ok, msg = send_to_recycle_bin(session)
        if ok:
            messagebox.showinfo("已删除备份", f"备份批次已移入回收站：\n{session}", parent=self.root)
        else:
            messagebox.showerror("删除失败", f"未能删除：\n{session}\n\n{msg}", parent=self.root)
        self._refresh_backups()

    # --------------------------- 清理 --------------------------- #
    def _start_clean(self, chosen_override=None):
        if self.cleaning or self.scanning:
            return
        chosen = list(chosen_override) if chosen_override is not None else [it for it in self.items if it.selected]
        if not chosen:
            messagebox.showinfo("未选择内容", "请先勾选要清理的缓存项。", parent=self.root)
            return
        # 祖先/后代同时入选时移除被覆盖的后代，避免重复备份删除与还原冲突
        chosen, covered = prune_covered_items(chosen)
        if covered:
            messagebox.showinfo("已合并重叠条目",
                                f"已自动跳过 {len(covered)} 个被上级目录覆盖的子项，"
                                "避免重复备份与还原冲突。", parent=self.root)
        if not chosen:
            return
        bad = [it for it in chosen if it.impact == "protected"]
        if bad:
            messagebox.showerror("存在受保护项", f"已选中 {len(bad)} 个受保护项，已阻止清理。", parent=self.root)
            return
        # 二次安全校验
        for it in chosen:
            p = os.path.normcase(os.path.abspath(it.path)).casefold()
            if p in NEVER_DELETE_SET or not any(is_within(p, r) for r in TARGET_ROOT_SET):
                messagebox.showerror("安全拦截", f"路径不在允许的清理范围内，已阻止：\n{it.path}",
                                     parent=self.root)
                return
            if is_reparse(it.path):
                messagebox.showerror("安全拦截", f"检测到链接/联接点，已阻止：\n{it.path}",
                                     parent=self.root)
                return

        total_size = sum(it.size for it in chosen)
        # 第 1 步：带左右双侧滚动条的清理确认窗口，列出全部受影响路径与备份选项
        dlg1 = CleanConfirmDialog(self, 1, chosen)
        if not dlg1.result:
            return
        do_backup = dlg1.do_backup

        stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
        # 未勾选备份时不创建任何备份目录或备份记录
        backup_root = (os.path.join(os.path.expanduser("~"), "AgentCacheCleaner_Backup", stamp)
                       if do_backup else "")
        if do_backup:
            free = shutil.disk_usage(os.path.splitdrive(backup_root)[0] + "\\").free
            if free < total_size * 1.05:
                messagebox.showerror("磁盘空间不足",
                                     f"备份需要约 {format_size(total_size)}，当前可用 {format_size(free)}。\n"
                                     "已取消清理，请先释放空间或选择跳过备份。", parent=self.root)
                return

        # 第 2 步：最终确认窗口（同样带左右双侧滚动条）
        dlg2 = CleanConfirmDialog(self, 2, chosen, backup_root=backup_root, do_backup=do_backup)
        if not dlg2.result:
            return

        self.cleaning = True
        self.clean_btn.configure(state="disabled", text="清理中...")
        self.scan_btn.configure(state="disabled")
        self.prog["value"] = 0
        self.status.configure(text="清理进行中，请勿关闭程序...")
        threading.Thread(target=self._clean_worker, args=(chosen, do_backup, backup_root),
                         daemon=True).start()

    def _clean_worker(self, chosen, do_backup, backup_root):
        ok_list, fail_list = [], []
        manifest = []
        to_delete = []
        chosen, _ = prune_covered_items(chosen)
        try:
            # 阶段 1：备份并记录清单（用于左下角备份区精确还原）
            for idx, it in enumerate(chosen, 1):
                if do_backup:
                    self.q.put(("progress", int(idx / len(chosen) * 45), f"备份 {it.name}"))
                    ok, dst, msg = backup_item(it.path, backup_root, it.target_id)
                    if not ok:
                        # 备份失败：跳过该条目（不删除）并继续处理其余条目
                        fail_list.append((it, "备份失败：" + msg))
                        continue
                    manifest.append({
                        "path": it.path, "target_id": it.target_id,
                        "target_name": it.target_name, "category": it.category,
                        "backup_rel": os.path.relpath(dst, backup_root),
                        "is_dir": it.is_dir, "size": it.size,
                    })
                else:
                    self.q.put(("progress", int(idx / len(chosen) * 45), f"校验 {it.name}"))
                    if not os.path.exists(it.path):
                        fail_list.append((it, "条目已不存在"))
                        continue
                to_delete.append(it)
            if do_backup:
                if manifest:
                    self._write_manifest(backup_root, manifest)
                else:
                    # 没有任何条目备份成功：不留下空的备份记录
                    shutil.rmtree(backup_root, ignore_errors=True)
            # 阶段 2：分批送入回收站（每批 <= 10；失败条目跳过，继续清理后续条目）
            total = max(len(to_delete), 1)
            done_count = 0
            for bstart in range(0, len(to_delete), BATCH_SIZE):
                batch = to_delete[bstart:bstart + BATCH_SIZE]
                for it in batch:
                    done_count += 1
                    pct = 45 + int(done_count / total * 55)
                    self.q.put(("progress", min(pct, 99), f"清理 {it.name}"))
                    ok, msg = send_to_recycle_bin(it.path)
                    if ok:
                        ok_list.append(it)
                    else:
                        fail_list.append((it, msg))
        finally:
            self.q.put(("clean_done", ok_list, fail_list, backup_root, do_backup))

    @staticmethod
    def _write_manifest(backup_root, manifest):
        try:
            os.makedirs(backup_root, exist_ok=True)
            with open(os.path.join(backup_root, "manifest.json"), "w", encoding="utf-8") as f:
                json.dump({"version": APP_VERSION,
                           "created": datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                           "items": manifest}, f, ensure_ascii=False, indent=2)
        except OSError:
            pass

    def _on_clean_done(self, ok_list, fail_list, backup_root, do_backup):
        self.cleaning = False
        self.clean_btn.configure(state="normal", text="一键清理所选")
        self.scan_btn.configure(state="normal")
        self.prog["value"] = 100
        freed = sum(it.size for it in ok_list)
        self._append_clean_history(ok_list, fail_list, backup_root, do_backup, freed)
        self.status.configure(text=f"清理结束：成功 {len(ok_list)} 项，释放 {format_size(freed)}，跳过/失败 {len(fail_list)} 项")

        # 写操作日志
        log_dir = os.path.join(os.path.expanduser("~"), "AgentCacheCleaner_Backup")
        try:
            os.makedirs(log_dir, exist_ok=True)
            log_path = os.path.join(log_dir, f"清理日志_{datetime.datetime.now().strftime('%Y%m%d_%H%M%S')}.txt")
            with open(log_path, "w", encoding="utf-8") as f:
                f.write(f"{APP_TITLE} 清理日志 {datetime.datetime.now()}\n")
                f.write(f"备份目录：{backup_root if do_backup else '（已跳过）'}\n")
                f.write(f"成功 {len(ok_list)} 项，释放 {format_size(freed)}；失败/跳过 {len(fail_list)} 项\n\n")
                f.write("=== 成功 ===\n")
                for it in ok_list:
                    f.write(f"{it.target_name}\t{it.category}\t{format_size(it.size)}\t{it.path}\n")
                if fail_list:
                    f.write("\n=== 失败/跳过 ===\n")
                    for it, msg in fail_list:
                        f.write(f"{it.path}\t{msg}\n")
        except Exception:
            log_path = ""

        msg = (f"清理完成。\n\n成功：{len(ok_list)} 项，约 {format_size(freed)}\n"
               f"失败/跳过：{len(fail_list)} 项\n"
               + (f"备份位置：{backup_root}\n（确认各程序正常后可自行删除备份；清理项也可从回收站还原）\n"
                  if do_backup else "未创建备份；清理项已移入回收站，可在回收站还原。\n")
               + ("\n已跳过失败条目并继续完成其余条目的清理。\n" if fail_list else "")
               + (f"\n详细日志：{log_path}" if log_path else ""))
        # 关闭明细窗口并重新扫描刷新列表
        for w in list(self.detail_windows):
            try:
                w.close()
            except tk.TclError:
                pass
        self._refresh_backups()
        self._start_scan()
        if fail_list:
            # 有失败条目：弹出失败明细窗口（逐条显示原因分析，右键可打开所在文件夹）
            CleanFailDialog(self, fail_list, ok_list, freed, backup_root, do_backup, log_path)
        else:
            messagebox.showinfo("清理结果", msg, parent=self.root)

    # --------------------------- 其他 --------------------------- #
    def _export_report(self):
        if not self.items:
            messagebox.showinfo("无数据", "请先执行扫描。", parent=self.root)
            return
        p = filedialog.asksaveasfilename(
            title="导出扫描报告", defaultextension=".csv",
            initialfile=f"智能体清理扫描_{datetime.datetime.now().strftime('%Y%m%d_%H%M')}.csv",
            filetypes=[("CSV 文件", "*.csv")], parent=self.root)
        if not p:
            return
        try:
            with open(p, "w", encoding="utf-8-sig", newline="") as f:
                w = csv.writer(f)
                w.writerow(["所属智能体", "路径", "占用类型", "字节数", "可读大小",
                            "文件数", "影响程度", "是否可清理", "对运行的影响", "修改时间"])
                for it in self.items:
                    w.writerow([it.target_name, it.path, it.category, it.size,
                                format_size(it.size), it.file_count,
                                IMPACT_META[it.impact][0],
                                "否（受保护）" if it.impact == "protected" else "是",
                                it.reason, it.mtime])
            messagebox.showinfo("导出成功", f"报告已保存：\n{p}", parent=self.root)
        except Exception as e:
            messagebox.showerror("导出失败", str(e), parent=self.root)

    def _show_rules(self):
        C = self.C
        w = tk.Toplevel(self.root)
        w.title("扫描规则与安全保护说明")
        center_window(w, self.root, 720, 460)
        w.configure(bg=C["SURFACE"])
        txt = tk.Text(w, bg=C["SURFACE"], fg=C["FG"], relief="flat", wrap="word",
                      font=("Microsoft YaHei UI", 10), padx=16, pady=14)
        self._reg(w, bg="SURFACE")
        self._reg(txt, bg="SURFACE", fg="FG")
        txt.pack(fill="both", expand=True)
        content = rf"""{APP_TITLE} — 规则与安全说明

一、影响程度分级
  • 安全（绿色）：浏览器/渲染/磁盘缓存，程序会自动重建，不影响运行。
  • 低（青色）：日志、崩溃转储、临时输出，不影响运行，仅丢失排障线索。
  • 中（橙色）：更新包、安装缓存、临时会话状态，不影响核心功能，可能触发重新下载或丢失未保存的临时状态。
  • 受保护（灰色/红色）：凭据、Cookie、配置、核心数据库、运行时、聊天记录、未知目录 —— 一律禁止勾选清理。

二、识别原则（白名单）
  只有明确命中缓存/日志/临时/更新包规则的条目才允许清理；其余任何未识别内容
  默认受保护。应用根目录（如 .workbuddy-ai、.workbuddy、User Data 等）本身禁止清理。
  精确保护名单、数据库与日志后缀拦截始终最高；其后精确白名单（缓存/日志/更新/会话）
  优先于「名称含 cert/token/key 等凭据特征」的子串保护，避免已核验的证书吊销缓存等
  网络缓存被误判，未知名称仍受子串保护。时间戳剪贴板图片按文件名正则识别为中影响，
  不进入默认「安全+日志」预设；清理后无法回溯历史剪贴板图片，不影响程序运行。

三、防误删机制
  1. 扫描阶段完全只读，不修改、不移动、不删除任何文件。
  2. 清理前弹窗列出受影响路径与风险，需两次确认。
  3. 默认先完整备份到 %USERPROFILE%\\AgentCacheCleaner_Backup\\时间戳\\
     单个条目备份失败时跳过该条目（不删除）并继续其余条目；磁盘空间不足会拦截。
  4. 通过 Windows 回收站删除（可还原），不做永久删除。
  5. 每批最多 {BATCH_SIZE} 项，逐批校验；失败条目跳过并继续清理其余条目，
     清理结束后弹窗列出失败条目与原因分析，可右键打开所在文件夹。
  6. 拒绝符号链接/联接点、拒绝盘符根目录、拒绝扫描根目录之外的路径。
  7. 在线更新默认直连；检查更新失败或下载前会测速并由用户选择是否启用加速代理。
     下载后校验大小与 SHA-256，校验通过则退出主程序，新版本另存为同目录下带版本号
     的文件（如「智能体清理助手-v2.8.3.exe」），不替换旧程序；随后打开所在文件夹
     选中新文件，由用户自行运行新版本。校验或另存失败只提示原因，绝不动旧程序。
"""
        txt.insert("1.0", content)
        txt.configure(state="disabled")
        self._btn(w, "关闭", w.destroy, bg="SURFACE2").pack(pady=(0, 12))

    def _check_update_manual(self):
        self._skipped_tag = ""  # 手动检查忽略此前的跳过记录
        self._check_update(True)

    def _check_update(self, manual=False, use_proxy=False):
        """后台只读检查更新；直连失败仅手动触发时询问是否使用加速代理重试。"""
        if self._update_busy:
            return
        self._update_busy = True
        if manual:
            self.status.configure(
                text="正在通过加速代理检查更新..." if use_proxy else "正在检查更新...")

        def worker():
            try:
                info = (fetch_latest_release_via_proxy() if use_proxy
                        else fetch_latest_release())
                self.q.put(("update_found", info, manual))
            except Exception as exc:
                self.q.put(("update_error", str(exc), manual, use_proxy))
            finally:
                self._update_busy = False

        threading.Thread(target=worker, daemon=True).start()

    def _on_update_found(self, info, manual):
        tag = info.get("tag", "")
        newer = bool(tag) and parse_version(tag) > parse_version(APP_VERSION)
        if newer and (manual or tag != self._skipped_tag):
            UpdateDialog(self, info)
        elif manual:
            messagebox.showinfo("检查更新",
                                f"当前已是最新版本 v{APP_VERSION}，无需更新。",
                                parent=self.root)

    def _on_update_error(self, err, manual, use_proxy=False):
        if not manual:
            return  # 后台自动检查失败保持静默
        if use_proxy:
            messagebox.showwarning(
                "检查更新失败",
                "使用加速代理检查更新仍失败，可稍后重试或跳转下载页面。",
                parent=self.root)
            return
        self.status.configure(text="直连检查更新失败，等待选择重试方式")
        UpdateCheckRetryDialog(self, self._check_update_manual,
                               lambda: self._check_update(True, use_proxy=True))

    def _poll(self):
        self._poll_id = None
        if self._closing:
            return
        try:
            while True:
                msg = self.q.get_nowait()
                tag = msg[0]
                if tag == "progress":
                    self.prog["value"] = msg[1]
                    self.status.configure(text=msg[2])
                elif tag == "scan_done":
                    self._on_scan_done(msg[1], msg[2])
                elif tag == "clean_done":
                    self._on_clean_done(msg[1], msg[2], msg[3], msg[4])
                elif tag == "backup_msg":
                    self.status.configure(text=msg[1])
                elif tag == "backup_done":
                    self._on_backup_done(msg[1], msg[2], msg[3], msg[4], msg[5])
                elif tag == "update_found":
                    self._on_update_found(msg[1], msg[2])
                elif tag == "update_error":
                    self._on_update_error(msg[1], msg[2],
                                          msg[3] if len(msg) > 3 else False)
        except queue.Empty:
            pass
        except tk.TclError:
            return  # 窗口已销毁：静默停止轮询
        if not self._closing:
            self._poll_id = self._after(80, self._poll)

    def _on_close(self):
        if self._closing:
            return
        if self.scanning or self.cleaning:
            if not messagebox.askokcancel("请等待", "扫描或清理正在进行中，确定退出吗？", parent=self.root):
                return
        self.shutdown()


class CleanConfirmDialog:
    """清理确认窗口：左右双侧垂直滚动条展示完整受影响路径清单与风险分析。"""

    def __init__(self, app, step, chosen, backup_root="", do_backup=True):
        self.app = app
        self.result = False
        self.do_backup = do_backup
        C = app.C

        w = tk.Toplevel(app.root)
        self.w = w
        w.title(f"清理前确认（第 {step} 步 / 共 2 步）")
        center_window(w, app.root, 1040, 660)
        w.minsize(780, 500)
        w.configure(bg=C["BG"])
        app._reg(w, bg="BG")
        w.transient(app.root)
        w.grab_set()
        w.protocol("WM_DELETE_WINDOW", self.cancel)

        outer = tk.Frame(w, bg=C["BG"], padx=16, pady=12)
        app._reg(outer, bg="BG")
        outer.pack(fill="both", expand=True)

        warn = tk.Frame(outer, bg=C["WARN_BG"], padx=12, pady=8)
        app._reg(warn, bg="WARN_BG")
        warn.pack(fill="x", pady=(0, 8))
        wl = tk.Label(warn, bg=C["WARN_BG"], fg=C["RED"], anchor="w", justify="left",
                      font=("Microsoft YaHei UI", 11, "bold"),
                      text="⚠️ 此操作非常危险，可能导致不可逆的数据丢失！")
        app._reg(wl, bg="WARN_BG", fg="RED")
        wl.pack(fill="x")

        total = sum(it.size for it in chosen)
        by_impact = {}
        by_cat = {}
        for it in chosen:
            by_impact[it.impact] = by_impact.get(it.impact, 0) + 1
            by_cat[it.category] = by_cat.get(it.category, 0) + it.size
        impact_txt = " / ".join(f"{IMPACT_META[k][0]} {v} 项" for k, v in by_impact.items())
        cats = sorted(by_cat.items(), key=lambda x: -x[1])[:5]
        cat_txt = "、".join(f"{k}({format_size(v)})" for k, v in cats)
        summary = (f"共 {len(chosen)} 项 · 合计 {format_size(total)}    |    {impact_txt}\n"
                   f"主要占用类型：{cat_txt}\n"
                   "风险说明：安全/低影响项不影响运行，仅丢失缓存与日志；中影响项不影响核心功能，"
                   "但可能触发重新下载或丢失临时会话状态。所有项目均送入「回收站」，可还原。")
        sl = tk.Label(outer, bg=C["BG"], fg=C["FG"], justify="left", anchor="w",
                      font=("Microsoft YaHei UI", 9), text=summary)
        app._reg(sl, bg="BG", fg="FG")
        sl.pack(fill="x", pady=(0, 8))

        # 左右双侧垂直滚动条 + 底部水平滚动条：仅内容超出时显示，滑块可直接拖动
        box = tk.Frame(outer, bg=C["SURFACE"], padx=2, pady=2)
        app._reg(box, bg="SURFACE")
        box.pack(fill="both", expand=True)
        box.pack_propagate(False)
        sf = tk.Frame(box, bg=C["SURFACE"])
        app._reg(sf, bg="SURFACE")
        sf.pack(fill="both", expand=True)
        sf.columnconfigure(1, weight=1)
        sf.rowconfigure(0, weight=1)
        sf.pack_propagate(False)
        txt = tk.Text(sf, bg=C["SURFACE2"], fg=C["FG"], relief="flat", wrap="none",
                      font=("Consolas", 9), highlightthickness=0, padx=8, pady=6)
        app._reg(txt, bg="SURFACE2", fg="FG")
        attach_scrollbars(txt, sf, horizontal=True)
        for tag, key in (("safe", "GREEN"), ("low", "CYAN"),
                         ("medium", "ORANGE"), ("protected", "RED")):
            txt.tag_configure(tag, foreground=C[key])
        txt.configure(state="normal")
        for it in chosen:
            line = f"[{IMPACT_META[it.impact][0]:<4}] {format_size(it.size):>10s}  {it.category:<18}  {it.path}\n"
            txt.insert("end", line, (it.impact,))
        txt.configure(state="disabled")

        if step == 1:
            # 放大的备份提示框：突出「先创建完整备份」及不备份时的回收站还原说明
            self.backup_var = tk.BooleanVar(value=True)
            bk_box = tk.Frame(outer, bg=C["SURFACE2"], padx=14, pady=10,
                              highlightbackground=C["ACCENT"], highlightthickness=2)
            app._reg(bk_box, bg="SURFACE2", highlightbackground="ACCENT")
            bk_box.pack(fill="x", pady=(8, 0))
            bc = tk.Checkbutton(
                bk_box, text="先创建完整备份（强烈建议，额外占用约同等空间）",
                variable=self.backup_var, bg=C["SURFACE2"], fg=C["FG"],
                activebackground=C["SURFACE2"], activeforeground=C["FG"],
                selectcolor=C["SURFACE"], relief="flat", anchor="w",
                font=("Microsoft YaHei UI", 12, "bold"))
            app._reg(bc, bg="SURFACE2", fg="FG", activebackground="SURFACE2",
                     activeforeground="FG", selectcolor="SURFACE")
            bc.pack(fill="x", anchor="w")
            d1 = tk.Label(
                bk_box, anchor="w", justify="left", bg=C["SURFACE2"], fg=C["MUTED"],
                font=("Microsoft YaHei UI", 9),
                text="备份保存于 %USERPROFILE%\\AgentCacheCleaner_Backup\\时间戳，可在主界面左下角备份区查看、恢复或删除。")
            app._reg(d1, bg="SURFACE2", fg="MUTED")
            d1.pack(fill="x", anchor="w", pady=(4, 0))
            self.backup_hint = tk.Label(
                bk_box, anchor="w", justify="left", bg=C["SURFACE2"], fg=C["MUTED"],
                font=("Microsoft YaHei UI", 10, "bold"),
                text="如不创建完整备份，清理项仍会移入 Windows 回收站，可自行在回收站还原（清空回收站后无法恢复）。")
            app._reg(self.backup_hint, bg="SURFACE2", fg="MUTED")
            self.backup_hint.pack(fill="x", anchor="w", pady=(4, 0))
            self.backup_var.trace_add("write", lambda *_: self._update_backup_hint())
            self._update_backup_hint()

        bottom = tk.Frame(outer, bg=C["BG"])
        app._reg(bottom, bg="BG")
        bottom.pack(fill="x", pady=(10, 0))
        if step == 1:
            app._btn(bottom, "取消", self.cancel).pack(side="right", padx=(8, 0))
            app._btn(bottom, "下一步（第 2 步）", self.confirm,
                     bg="ACCENT", fg="BTN_ACTIVE_FG", bold=True).pack(side="right")
        else:
            note = ("备份位置：" + backup_root + "\n" if do_backup
                    else "⚠ 未创建完整备份，清理项已移入回收站，可自行在回收站还原！\n")
            note += ("方式：移入回收站，每批最多 10 项逐批校验；失败条目自动跳过并继续清理其余条目。\n"
                     + ("注意：检测到相关程序正在运行，部分缓存可能被占用而跳过。"
                        if app.running_procs else ""))
            nl = tk.Label(bottom, bg=C["BG"], fg=C["MUTED"], justify="left", anchor="w",
                          font=("Microsoft YaHei UI", 9), text=note)
            app._reg(nl, bg="BG", fg="MUTED")
            nl.pack(side="left", fill="x", expand=True)
            app._btn(bottom, "取消", self.cancel).pack(side="right", padx=(8, 0))
            app._btn(bottom, "确认清理", self.confirm,
                     bg="RED", fg="WHITE", bold=True).pack(side="right")

        w.wait_window(w)

    def _update_backup_hint(self):
        """未勾选备份时，将回收站还原提示高亮为警示色。"""
        if not hasattr(self, "backup_hint"):
            return
        C = self.app.C
        key = "MUTED" if self.backup_var.get() else "ORANGE"
        self.backup_hint.configure(fg=C[key])
        self.app._reg(self.backup_hint, fg=key)

    def confirm(self):
        if hasattr(self, "backup_var"):
            self.do_backup = self.backup_var.get()
        self.result = True
        self.w.destroy()

    def cancel(self):
        self.result = False
        self.w.destroy()


class DetailWindow:
    """点击汇总卡片弹出的明细窗口，可直接勾选并清理该类内容。"""

    def __init__(self, app, title, impacts, allow_clean=True, target_id=None):
        self.app = app
        self.title_text = title
        self.impacts = set(impacts or [])
        self.allow_clean = allow_clean
        self.target_id = target_id
        C = app.C

        self.w = tk.Toplevel(app.root)
        self.w.title(title)
        center_window(self.w, app.root, 1080, 620)
        self.w.minsize(840, 480)
        self.w.configure(bg=C["BG"])
        app._reg(self.w, bg="BG")
        app.detail_windows.append(self)
        self.w.protocol("WM_DELETE_WINDOW", self.close)

        outer = tk.Frame(self.w, bg=C["BG"], padx=14, pady=12)
        app._reg(outer, bg="BG")
        outer.pack(fill="both", expand=True)

        hdr = tk.Frame(outer, bg=C["BG"])
        app._reg(hdr, bg="BG")
        hdr.pack(fill="x", pady=(0, 8))
        ttk.Label(hdr, text=title, style="Header.TLabel").pack(side="left")
        app._btn(hdr, "关闭", self.close).pack(side="right")

        self.info = ttk.Label(outer, text="", style="Muted.TLabel")
        self.info.pack(anchor="w", pady=(0, 8))

        tree_card = tk.Frame(outer, bg=C["SURFACE"], padx=8, pady=8)
        app._reg(tree_card, bg="SURFACE")
        tree_card.pack(fill="both", expand=True)
        tree_card.pack_propagate(False)
        sf = tk.Frame(tree_card, bg=C["SURFACE"])
        app._reg(sf, bg="SURFACE")
        sf.pack(fill="both", expand=True)
        sf.columnconfigure(1, weight=1)
        sf.rowconfigure(0, weight=1)
        sf.pack_propagate(False)
        cols = ("sel", "app", "path", "type", "size", "impact", "note")
        self.tree = ttk.Treeview(sf, columns=cols, show="headings", selectmode="extended")
        headings = {
            "sel": ("选", 42), "app": ("所属智能体", 130), "path": ("路径（C 盘，可拖动表头调宽）", 760),
            "type": ("占用类型", 130), "size": ("占用大小", 100),
            "impact": ("影响程度", 85), "note": ("清理影响说明", 280),
        }
        for col in cols:
            self.tree.heading(col, text=headings[col][0],
                              command=lambda c2=col: self._sort(c2))
            self.tree.column(col, width=headings[col][1], anchor="w", stretch=False)
        self.tree.tag_configure("sel", background=C["SEL_BG"])
        attach_scrollbars(self.tree, sf, horizontal=True)
        enable_tree_column_resize(self.tree)
        attach_tree_tooltip(self.tree, app)
        self.by_key = {}
        self.tree.bind("<Button-1>", self._on_click)
        self.tree.bind("<Button-3>", lambda e: app._on_right_click(e, self.tree, self.by_key, self._toggle))

        bot = tk.Frame(outer, bg=C["BG"])
        app._reg(bot, bg="BG")
        bot.pack(fill="x", pady=(10, 0))
        app._btn(bot, "全选本类", lambda: self._select_all(True)).pack(side="left", padx=(0, 6))
        app._btn(bot, "取消全选", lambda: self._select_all(False)).pack(side="left", padx=(0, 6))
        app._btn(bot, "导出明细", self._export).pack(side="left")
        self.clean_btn = app._btn(bot, "直接清理所选", self._clean, bg="RED", fg="WHITE", bold=True)
        if self.allow_clean:
            self.clean_btn.pack(side="right")
        ttk.Label(bot, text="右键路径可打开文件夹 / 复制路径",
                  style="Muted.TLabel").pack(side="right", padx=(0, 12))
        self.refresh()

    def items(self):
        if self.target_id:
            return [it for it in self.app.items if it.target_id == self.target_id]
        return [it for it in self.app.items if it.impact in self.impacts]

    def refresh(self):
        try:
            for iid in self.tree.get_children():
                self.tree.delete(iid)
        except tk.TclError:
            return
        items = self.items()
        self.by_key = {it.key: it for it in items}
        C = self.app.C
        for tag, key in (("safe", "GREEN"), ("low", "CYAN"),
                         ("medium", "ORANGE"), ("protected", "MUTED")):
            self.tree.tag_configure(tag, foreground=C[key])
        self.tree.tag_configure("sel", background=C["SEL_BG"])
        for it in items:
            mark = ("☑" if it.selected else "☐") if it.impact != "protected" else "🔒"
            tags = (it.impact, "sel") if (it.selected and it.impact != "protected") else (it.impact,)
            self.tree.insert("", "end", iid=it.key, tags=tags,
                             values=(mark, self.app._app_label(it), it.path, it.category,
                                     format_size(it.size), IMPACT_META[it.impact][0], it.reason))
        n = len(items)
        total = sum(it.size for it in items)
        cn = sum(1 for it in items if it.selected and it.impact != "protected")
        cs = sum(it.size for it in items if it.selected and it.impact != "protected")
        self.info.configure(text=f"共 {n} 项 · 合计 {format_size(total)}    |    已选 {cn} 项 · {format_size(cs)}"
                                 + ("" if self.allow_clean else "    |    受保护项目不可清理"))
        if self.allow_clean:
            self.clean_btn.configure(text=f"直接清理所选 ({cn} 项)")

    def _sort(self, col):
        items = self.items()
        keys = {"size": lambda x: x.size, "impact": lambda x: x.impact,
                "app": lambda x: x.target_name, "type": lambda x: x.category,
                "path": lambda x: x.path, "sel": lambda x: x.selected,
                "note": lambda x: x.reason}
        items.sort(key=keys.get(col, lambda x: x.path), reverse=(col == "size"))
        self._sorted_keys = [it.key for it in items]
        self.refresh()
        try:
            for idx, iid in enumerate(self._sorted_keys):
                self.tree.move(iid, "", idx)
        except tk.TclError:
            pass

    def _toggle(self, it):
        if it.impact == "protected":
            messagebox.showinfo("受保护项目", f"该项为「{it.category}」，禁止清理。\n\n原因：{it.reason}",
                                parent=self.w)
            return
        it.selected = not it.selected
        self.refresh()
        self.app._sync_from_detail()

    def _on_click(self, event):
        if self.tree.identify_column(event.x) != "#1":
            return
        row = self.tree.identify_row(event.y)
        if row in self.by_key:
            self._toggle(self.by_key[row])
            return "break"

    def _select_all(self, val):
        for it in self.items():
            if it.impact != "protected":
                it.selected = val
        self.refresh()
        self.app._sync_from_detail()

    def _export(self):
        p = filedialog.asksaveasfilename(
            title="导出明细", defaultextension=".csv",
            initialfile=f"{self.title_text}_{datetime.datetime.now().strftime('%Y%m%d_%H%M')}.csv",
            filetypes=[("CSV 文件", "*.csv")], parent=self.w)
        if not p:
            return
        try:
            with open(p, "w", encoding="utf-8-sig", newline="") as f:
                w = csv.writer(f)
                w.writerow(["所属智能体", "路径", "占用类型", "字节数", "可读大小",
                            "文件数", "影响程度", "对运行的影响", "修改时间"])
                for it in self.items():
                    w.writerow([it.target_name, it.path, it.category, it.size,
                                format_size(it.size), it.file_count,
                                IMPACT_META[it.impact][0], it.reason, it.mtime])
            messagebox.showinfo("导出成功", f"明细已保存：\n{p}", parent=self.w)
        except Exception as e:
            messagebox.showerror("导出失败", str(e), parent=self.w)

    def _clean(self):
        chosen = [it for it in self.items() if it.selected and it.impact != "protected"]
        if not chosen:
            messagebox.showinfo("未选择内容", "请先在本窗口勾选要清理的项目。", parent=self.w)
            return
        self.close()
        self.app._start_clean(chosen)

    def close(self):
        if self in self.app.detail_windows:
            self.app.detail_windows.remove(self)
        self.w.destroy()


class BackupDetailWindow:
    """查看某次备份中包含的具体内容，并支持恢复全部或勾选恢复。"""

    def __init__(self, app, session_dir):
        self.app = app
        self.session = session_dir
        self.records = app._load_manifest(session_dir)
        C = app.C
        w = tk.Toplevel(app.root)
        self.w = w
        w.title(f"备份内容 — {os.path.basename(session_dir)}")
        center_window(w, app.root, 1040, 580)
        w.minsize(800, 460)
        w.configure(bg=C["BG"])
        app._reg(w, bg="BG")
        w.protocol("WM_DELETE_WINDOW", w.destroy)

        outer = tk.Frame(w, bg=C["BG"], padx=14, pady=12)
        app._reg(outer, bg="BG")
        outer.pack(fill="both", expand=True)
        hdr = tk.Frame(outer, bg=C["BG"])
        app._reg(hdr, bg="BG")
        hdr.pack(fill="x", pady=(0, 6))
        ttk.Label(hdr, text=f"备份批次：{os.path.basename(session_dir)}", style="Header.TLabel").pack(side="left")
        app._btn(hdr, "关闭", w.destroy).pack(side="right")
        total = sum(int(r.get("size", 0)) for r in self.records)
        ttk.Label(outer, text=f"共 {len(self.records)} 项 · {format_size(total)}  |  "
                              "恢复时若原位置已存在则跳过，不覆盖现有文件",
                  style="Muted.TLabel").pack(anchor="w", pady=(0, 8))

        card = tk.Frame(outer, bg=C["SURFACE"], padx=8, pady=8)
        app._reg(card, bg="SURFACE")
        card.pack(fill="both", expand=True)
        card.pack_propagate(False)
        cols = ("sel", "target", "path", "type", "size", "backup")
        sf = tk.Frame(card, bg=C["SURFACE"])
        app._reg(sf, bg="SURFACE")
        sf.pack(fill="both", expand=True)
        sf.columnconfigure(1, weight=1)
        sf.rowconfigure(0, weight=1)
        sf.pack_propagate(False)
        self.tree = ttk.Treeview(sf, columns=cols, show="headings", selectmode="extended")
        for col, text, width in (("sel", "选", 42), ("target", "所属智能体", 120),
                                 ("path", "原路径（恢复位置，可拖动表头调宽）", 460),
                                 ("type", "占用类型", 130), ("size", "大小", 95),
                                 ("backup", "备份相对路径", 240)):
            self.tree.heading(col, text=text)
            self.tree.column(col, width=width, anchor="w", stretch=False)
        attach_scrollbars(self.tree, sf, horizontal=True)
        enable_tree_column_resize(self.tree)
        attach_tree_tooltip(self.tree, app)
        self.by_key = {}
        for idx, rec in enumerate(self.records):
            key = str(idx)
            self.by_key[key] = rec
            self.tree.insert("", "end", iid=key, values=(
                "☑", rec.get("target_name", ""), rec.get("path", ""),
                rec.get("category", ""), format_size(int(rec.get("size", 0))),
                rec.get("backup_rel", "")))
        self.tree.bind("<Button-1>", self._on_click)
        self.tree.bind("<Button-3>", self._on_right_click)

        bot = tk.Frame(outer, bg=C["BG"])
        app._reg(bot, bg="BG")
        bot.pack(fill="x", pady=(10, 0))
        app._btn(bot, "全选", self._select_all).pack(side="left", padx=(0, 6))
        app._btn(bot, "取消全选", lambda: self._select_all(False)).pack(side="left")
        app._btn(bot, "恢复勾选内容", self._restore_selected,
                 bg="ACCENT", fg="BTN_ACTIVE_FG", bold=True).pack(side="right", padx=(6, 0))
        app._btn(bot, "恢复全部", self._restore_all,
                 bg="GREEN", fg="BTN_ACTIVE_FG", bold=True).pack(side="right")

    def _on_click(self, e):
        if self.tree.identify_column(e.x) != "#1":
            return
        row = self.tree.identify_row(e.y)
        if row:
            vals = list(self.tree.item(row, "values"))
            vals[0] = "☐" if vals[0] == "☑" else "☑"
            self.tree.item(row, values=vals)
            return "break"

    def _on_right_click(self, e):
        row = self.tree.identify_row(e.y)
        if not row or row not in self.by_key:
            return
        rec = self.by_key[row]
        self.tree.selection_set(row)
        C = self.app.C
        m = tk.Menu(self.w, tearoff=0, bg=C["SURFACE"], fg=C["FG"],
                    activebackground=C["ACTIVE_BG"], activeforeground=C["FG"])
        m.add_command(label="📂 打开备份所在文件夹",
                      command=lambda: self.app._open_path(
                          os.path.dirname(os.path.join(self.session, rec.get("backup_rel", "")))))
        m.add_command(label="📂 打开原位置文件夹",
                      command=lambda: self.app._open_path(os.path.dirname(rec.get("path", ""))))
        try:
            m.tk_popup(e.x_root, e.y_root)
        finally:
            m.grab_release()

    def _select_all(self, val=True):
        for row in self.tree.get_children():
            vals = list(self.tree.item(row, "values"))
            vals[0] = "☑" if val else "☐"
            self.tree.item(row, values=vals)

    def _chosen_records(self):
        out = []
        for row in self.tree.get_children():
            if self.tree.item(row, "values")[0] == "☑" and row in self.by_key:
                out.append(self.by_key[row])
        return out

    def _restore_selected(self):
        recs = self._chosen_records()
        if not recs:
            messagebox.showinfo("未选择", "请先勾选要恢复的内容。", parent=self.w)
            return
        self.w.destroy()
        self.app._restore_backup(self.session, recs)

    def _restore_all(self):
        self.w.destroy()
        self.app._restore_backup(self.session, self.records)


class UpdateCheckRetryDialog:
    """手动检查更新直连失败时的主题对话框：由用户决定是否用加速代理重试。"""

    def __init__(self, app, on_direct, on_proxy):
        self.app = app
        self._on_direct = on_direct
        self._on_proxy = on_proxy
        self._done = False
        C = app.C
        w = tk.Toplevel(app.root)
        self.w = w
        w.title("检查更新失败")
        center_window(w, app.root, 500, 230)
        w.resizable(False, False)
        w.configure(bg=C["BG"])
        app._reg(w, bg="BG")
        w.transient(app.root)
        w.grab_set()
        w.protocol("WM_DELETE_WINDOW", self.cancel)

        outer = tk.Frame(w, bg=C["BG"], padx=20, pady=18)
        app._reg(outer, bg="BG")
        outer.pack(fill="both", expand=True)
        tk.Label(outer, text="直连检查更新失败", bg=C["BG"], fg=C["ACCENT"],
                 anchor="w", font=("Microsoft YaHei UI", 14, "bold")).pack(anchor="w")
        msg = tk.Label(outer,
                       text="未能连接到更新服务器，是否使用加速代理重试？\n"
                            "也可重试直连、稍后再试或跳转下载页面。",
                       bg=C["BG"], fg=C["MUTED"], justify="left", anchor="w",
                       font=("Microsoft YaHei UI", 10))
        app._reg(msg, bg="BG", fg="MUTED")
        msg.pack(anchor="w", pady=(12, 20))
        bot = tk.Frame(outer, bg=C["BG"])
        app._reg(bot, bg="BG")
        bot.pack(fill="x")
        app._btn(bot, "取消", self.cancel).pack(side="right")
        app._btn(bot, "重试直连", self.direct).pack(side="right", padx=(0, 8))
        app._btn(bot, "使用加速代理重试", self.proxy,
                 bg="ACCENT", fg="BTN_ACTIVE_FG", bold=True).pack(side="right", padx=(0, 8))

    def _close(self, action):
        if self._done:
            return
        self._done = True
        self.w.destroy()
        if action is not None:
            action()

    def direct(self):
        self._close(self._on_direct)

    def proxy(self):
        self._close(self._on_proxy)

    def cancel(self):
        self._close(None)


class DownloadMethodDialog:
    """测速后选择下载方式：展示直连与加速代理实测速度，严格按用户选择下载。"""

    def __init__(self, app, direct_result, proxy_result, on_choice):
        self.app = app
        self._on_choice = on_choice
        self._done = False
        C = app.C
        d_ok = bool(direct_result.get("ok"))
        p_ok = bool(proxy_result.get("ok"))
        d_speed = float(direct_result.get("speed") or 0.0) / 1024.0
        p_speed = float(proxy_result.get("speed") or 0.0) / 1024.0
        recommend_proxy = bool(p_ok and (not d_ok or p_speed > d_speed))

        w = tk.Toplevel(app.root)
        self.w = w
        w.title("选择下载方式")
        center_window(w, app.root, 520, 270)
        w.resizable(False, False)
        w.configure(bg=C["BG"])
        app._reg(w, bg="BG")
        w.transient(app.root)
        w.grab_set()
        w.protocol("WM_DELETE_WINDOW", self.cancel)

        outer = tk.Frame(w, bg=C["BG"], padx=20, pady=18)
        app._reg(outer, bg="BG")
        outer.pack(fill="both", expand=True)
        tk.Label(outer, text="测速完成，请选择下载方式", bg=C["BG"], fg=C["ACCENT"],
                 anchor="w", font=("Microsoft YaHei UI", 14, "bold")).pack(anchor="w")

        def line_text(ok, speed, label, recommended):
            detail = f"{speed:.1f} KB/s" if ok else "不可用"
            return f"{label}：{detail}" + ("（推荐）" if recommended else "")

        d_line = line_text(d_ok, d_speed, "直连下载", d_ok and not recommend_proxy)
        p_line = line_text(p_ok, p_speed, "加速代理下载", recommend_proxy)
        card = tk.Frame(outer, bg=C["SURFACE"], padx=14, pady=12)
        app._reg(card, bg="SURFACE")
        card.pack(fill="x", pady=(14, 8))
        for text, color in ((d_line, "GREEN" if d_ok else "MUTED"),
                            (p_line, "GREEN" if p_ok else "MUTED")):
            lb = tk.Label(card, text=text, bg=C["SURFACE"], fg=C[color],
                          anchor="w", font=("Microsoft YaHei UI", 11, "bold"))
            app._reg(lb, bg="SURFACE", fg=color)
            lb.pack(anchor="w", pady=2)
        hint = tk.Label(outer, text="将严格按你的选择下载；校验通过后另存为带版本号的新文件，不替换旧程序。",
                        bg=C["BG"], fg=C["MUTED"], anchor="w", justify="left",
                        wraplength=470, font=("Microsoft YaHei UI", 9))
        app._reg(hint, bg="BG", fg="MUTED")
        hint.pack(anchor="w", pady=(0, 14))

        bot = tk.Frame(outer, bg=C["BG"])
        app._reg(bot, bg="BG")
        bot.pack(fill="x")
        app._btn(bot, "取消", self.cancel).pack(side="right")
        self.proxy_btn = app._btn(
            bot, "加速代理下载", self.proxy,
            bg="ACCENT" if recommend_proxy and p_ok else "SURFACE2",
            fg="BTN_ACTIVE_FG" if recommend_proxy and p_ok else "FG",
            bold=recommend_proxy and p_ok)
        self.proxy_btn.pack(side="right", padx=(0, 8))
        self.direct_btn = app._btn(
            bot, "直连下载", self.direct,
            bg="ACCENT" if d_ok and not recommend_proxy else "SURFACE2",
            fg="BTN_ACTIVE_FG" if d_ok and not recommend_proxy else "FG",
            bold=d_ok and not recommend_proxy)
        self.direct_btn.pack(side="right", padx=(0, 8))
        if not d_ok:
            self.direct_btn.configure(state="disabled", cursor="")
        if not p_ok:
            self.proxy_btn.configure(state="disabled", cursor="")

    def _close(self, choice):
        if self._done:
            return
        self._done = True
        self.w.destroy()
        if choice is not None:
            self._on_choice(choice)

    def direct(self):
        self._close(False)

    def proxy(self):
        self._close(True)

    def cancel(self):
        self._close(None)


class UpdateDialog:
    """发现新版本提示框：显示版本号与更新内容，可自动更新 / 跳转下载 / 跳过。"""

    def __init__(self, app, info):
        self.app = app
        self.info = info
        self.busy = False
        self._closed = False
        C = app.C

        w = tk.Toplevel(app.root)
        self.w = w
        w.title("发现新版本")
        center_window(w, app.root, 700, 540)
        w.minsize(560, 420)
        w.configure(bg=C["BG"])
        app._reg(w, bg="BG")
        w.transient(app.root)
        w.grab_set()
        w.protocol("WM_DELETE_WINDOW", self.skip)

        outer = tk.Frame(w, bg=C["BG"], padx=16, pady=14)
        app._reg(outer, bg="BG")
        outer.pack(fill="both", expand=True)
        outer.columnconfigure(0, weight=1)
        outer.rowconfigure(2, weight=1)

        hdr = tk.Frame(outer, bg=C["BG"])
        app._reg(hdr, bg="BG")
        hdr.grid(row=0, column=0, sticky="ew", pady=(0, 8))
        tk.Label(hdr, text=f"发现新版本 {info['tag']}", bg=C["BG"], fg=C["ACCENT"],
                 anchor="w", font=("Microsoft YaHei UI", 16, "bold")).pack(side="left")
        pub = f" · 发布于 {info['published']}" if info.get("published") else ""
        self.meta = tk.Label(hdr, text=f"当前版本 v{APP_VERSION}{pub}",
                             bg=C["BG"], fg=C["MUTED"], anchor="w",
                             font=("Microsoft YaHei UI", 9))
        app._reg(self.meta, bg="BG", fg="MUTED")
        self.meta.pack(side="right")

        title = info.get("name") or ""
        if title:
            lb = tk.Label(outer, text=title, bg=C["BG"], fg=C["FG"], anchor="w",
                          font=("Microsoft YaHei UI", 11, "bold"))
            app._reg(lb, bg="BG", fg="FG")
            lb.grid(row=1, column=0, sticky="ew", pady=(0, 8))

        box = tk.Frame(outer, bg=C["SURFACE"], padx=8, pady=8)
        app._reg(box, bg="SURFACE")
        box.grid(row=2, column=0, sticky="nsew")
        box.pack_propagate(False)
        sf = tk.Frame(box, bg=C["SURFACE"])
        app._reg(sf, bg="SURFACE")
        sf.pack(fill="both", expand=True)
        sf.pack_propagate(False)
        txt = tk.Text(sf, bg=C["SURFACE2"], fg=C["FG"], relief="flat", wrap="word",
                      font=("Microsoft YaHei UI", 10), padx=10, pady=8,
                      highlightthickness=0)
        app._reg(txt, bg="SURFACE2", fg="FG")
        attach_scrollbars(txt, sf, horizontal=True)
        txt.insert("1.0", info.get("body") or "（本次更新暂无说明）")
        txt.configure(state="disabled")

        self.status = tk.Label(outer, text="", bg=C["BG"], fg=C["MUTED"], anchor="w",
                               font=("Microsoft YaHei UI", 9))
        app._reg(self.status, bg="BG", fg="MUTED")
        self.status.grid(row=3, column=0, sticky="ew", pady=(8, 0))
        note = tk.Label(
            outer,
            text="下载与校验（大小与 SHA-256）通过后将退出主程序，新版本另存为带版本号的文件，"
                 "不替换旧程序，并打开所在文件夹选中新文件。",
            bg=C["BG"], fg=C["MUTED"], anchor="w", justify="left", wraplength=650,
            font=("Microsoft YaHei UI", 9))
        app._reg(note, bg="BG", fg="MUTED")
        note.grid(row=4, column=0, sticky="ew", pady=(4, 0))

        bot = tk.Frame(outer, bg=C["BG"])
        app._reg(bot, bg="BG")
        bot.grid(row=5, column=0, sticky="ew", pady=(12, 0))
        self.btn_update = app._btn(bot, "直接更新", self.direct_update,
                                   bg="ACCENT", fg="BTN_ACTIVE_FG", bold=True)
        self.btn_page = app._btn(bot, "跳转下载页面", self.open_page)
        self.btn_skip = app._btn(bot, "跳过不更新", self.skip)
        self.btn_update.pack(side="right")
        self.btn_page.pack(side="right", padx=(0, 8))
        self.btn_skip.pack(side="left")

    def _set_busy(self, busy):
        self.busy = busy
        state = "disabled" if busy else "normal"
        for b in (self.btn_update, self.btn_page, self.btn_skip):
            try:
                b.configure(state=state)
            except tk.TclError:
                pass

    def _alive(self):
        """对话框是否仍存在；已销毁时返回 False，避免对已销毁控件操作。"""
        if getattr(self, "_closed", False):
            return False
        try:
            return bool(self.w.winfo_exists())
        except tk.TclError:
            return False

    def _ui(self, func):
        """从工作线程安全调度 UI 回调：窗口已销毁或主循环已结束时静默忽略。"""
        def runner():
            if not self._alive():
                return
            try:
                func()
            except tk.TclError:
                pass
        try:
            self.w.after(0, runner)
        except (tk.TclError, RuntimeError):
            pass

    def _close(self):
        """幂等、安全地销毁对话框（释放 grab，忽略已销毁导致的 TclError）。"""
        if self._closed:
            return
        self._closed = True
        try:
            self.w.grab_release()
        except tk.TclError:
            pass
        try:
            self.w.destroy()
        except tk.TclError:
            pass

    def direct_update(self):
        if self.busy or not self._alive():
            return
        if not self.info.get("asset_url"):
            self.open_page()
            return
        if not getattr(sys, "frozen", False):
            messagebox.showinfo("直接更新",
                                "当前以源码方式运行，自动更新仅适用于 exe 版本。\n"
                                "已为你打开下载页面，下载新 exe 后替换即可。",
                                parent=self.w)
            self.open_page()
            return
        self._set_busy(True)
        self.status.configure(text="正在测速：直连 / 加速代理...")

        def worker():
            try:
                direct = probe_download_speed(self.info["asset_url"], False, timeout=7)
                proxy = probe_download_speed(self.info["asset_url"], True, timeout=7)
                self._ui(lambda: self._on_speed_done(direct, proxy))
            except Exception as exc:
                self._ui(lambda: self._update_failed(exc))

        threading.Thread(target=worker, daemon=True).start()

    def _on_speed_done(self, direct, proxy):
        if not self._alive():
            return

        def on_choice(use_proxy):
            if not self._alive():
                return
            if use_proxy is None:
                self._set_busy(False)
                self.status.configure(text="已取消下载")
            else:
                self._start_download(use_proxy)

        DownloadMethodDialog(self.app, direct, proxy, on_choice)

    def _start_download(self, use_proxy):
        """严格按用户选择下载：选代理只用代理，选直连只直连。"""
        self._set_busy(True)
        self.status.configure(
            text="正在通过加速代理下载新版本..." if use_proxy else "正在直连下载新版本...")

        def worker():
            tmp = os.path.join(os.environ.get("TEMP", os.path.expanduser("~")),
                               "agent_cleaner_update_" + self.info["tag"].lstrip("vV"))
            os.makedirs(tmp, exist_ok=True)
            dest = os.path.join(tmp, self.info["asset_name"] or "update.exe")

            def on_progress(done, total):
                pct = int(done / total * 100)
                self._ui(lambda: self.status.configure(
                    text=f"正在下载新版本 {self.info['tag']}：{pct}%  "
                         f"({format_size(done)} / {format_size(total)})"))

            try:
                download_selected(
                    self.info["asset_url"], dest,
                    self.info.get("size") or 0, self.info.get("sha256") or "",
                    use_proxy=use_proxy, progress_cb=on_progress, timeout=90)
                self._ui(lambda: self._finish_update(dest))
            except Exception as exc:
                self._ui(lambda: self._update_failed(exc, use_proxy))

        threading.Thread(target=worker, daemon=True).start()

    def _update_failed(self, exc, use_proxy=False):
        if not self._alive():
            return
        self._set_busy(False)
        self.status.configure(text="下载失败，可重新选择下载方式")
        msg = str(exc)
        if use_proxy or any(prefix in msg for prefix in GH_PROXY_PREFIXES):
            msg = GH_PROXY_ERROR
        messagebox.showerror(
            "更新失败",
            f"下载新版本失败：{msg}\n可重新选择下载方式或点击「跳转下载页面」手动下载。",
            parent=self.w)

    def _finish_update(self, dest):
        """校验已下载的新版本后启动外部更新辅助进程，并干净退出主程序（不替换旧程序）。"""
        if not self._alive():
            return
        try:
            expected_size = self.info.get("size") or 0
            expected_sha256 = self.info.get("sha256") or ""
            verify_update_file(dest, expected_size, expected_sha256)
            if not getattr(sys, "frozen", False):
                raise RuntimeError("当前以源码方式运行，自动更新仅适用于 exe 版本")
            new_path = launch_update_helper(
                dest, sys.executable, os.getpid(),
                expected_size, expected_sha256,
                version_tag=self.info.get("tag", ""), open_folder=True)
        except Exception as exc:
            # 辅助进程启动失败等异常：明确提示并保留主程序，不退出
            self._update_failed(exc)
            return
        try:
            self.status.configure(
                text=f"校验通过，新版本将另存为 {os.path.basename(new_path)}，正在退出主程序...")
            self.w.update_idletasks()
        except tk.TclError:
            pass
        self._close()
        self.app.shutdown()

    def open_page(self):
        url = self.info.get("url", "")
        self._close()
        webbrowser.open(url)

    def skip(self):
        save_skipped_tag(self.info.get("tag", ""))
        self.app._skipped_tag = self.info.get("tag", "")
        self._close()


class CleanFailDialog:
    """清理失败条目窗口：列出失败条目与原因分析，右键/双击可打开所在文件夹。"""

    def __init__(self, app, fail_list, ok_list, freed, backup_root, do_backup, log_path=""):
        self.app = app
        self.fail_list = list(fail_list)
        self.log_path = log_path
        self.rows = {}
        C = app.C
        w = tk.Toplevel(app.root)
        self.w = w
        w.title("清理失败条目")
        center_window(w, app.root, 1120, 620)
        w.minsize(820, 460)
        w.configure(bg=C["BG"])
        app._reg(w, bg="BG")
        w.transient(app.root)
        w.grab_set()

        outer = tk.Frame(w, bg=C["BG"], padx=14, pady=12)
        app._reg(outer, bg="BG")
        outer.pack(fill="both", expand=True)
        outer.columnconfigure(0, weight=1)
        outer.rowconfigure(2, weight=1, minsize=180)

        ttl = tk.Label(outer, text=f"清理完成：成功 {len(ok_list)} 项（释放 {format_size(freed)}），"
                                   f"失败并跳过 {len(self.fail_list)} 项",
                       bg=C["BG"], fg=C["FG"], font=("Microsoft YaHei UI", 12, "bold"),
                       anchor="w")
        app._reg(ttl, bg="BG", fg="FG")
        ttl.grid(row=0, column=0, sticky="w")

        tip = ("已跳过失败条目并继续完成其余条目的清理。下表列出失败条目及原因分析；"
               "右键条目或双击可打开所在文件夹。")
        lb = tk.Label(outer, text=tip, bg=C["BG"], fg=C["MUTED"],
                      font=("Microsoft YaHei UI", 9), anchor="w", justify="left")
        app._reg(lb, bg="BG", fg="MUTED")
        lb.grid(row=1, column=0, sticky="w", pady=(4, 8))

        card = tk.Frame(outer, bg=C["SURFACE"], padx=2, pady=2)
        app._reg(card, bg="SURFACE")
        card.grid(row=2, column=0, sticky="nsew")
        card.grid_propagate(False)
        sf = tk.Frame(card, bg=C["SURFACE"])
        app._reg(sf, bg="SURFACE")
        sf.pack(fill="both", expand=True)
        sf.pack_propagate(False)

        cols = ("idx", "target", "category", "size", "path", "reason")
        heads = [("序号", 50), ("扫描目标", 120), ("占用类型", 150),
                 ("大小", 90), ("路径", 420), ("失败原因分析", 470)]
        tree = ttk.Treeview(sf, columns=cols, show="headings", selectmode="browse")
        for col, (title, width) in zip(cols, heads):
            tree.heading(col, text=title)
            tree.column(col, width=width, anchor="w", stretch=False)
        self.tree = tree
        attach_scrollbars(tree, sf, horizontal=True)
        enable_tree_column_resize(tree)
        tree.bind("<Button-3>", self._on_right_click)
        tree.bind("<Double-1>", self._on_double_click)

        for i, (it, raw_msg) in enumerate(self.fail_list, 1):
            reason = analyze_failure(raw_msg, it.path)
            iid = f"f{i}"
            self.rows[iid] = (it, reason)
            tree.insert("", "end", iid=iid, values=(
                str(i), it.target_name or "", it.category or "",
                format_size(it.size or 0), it.path, reason))

        foot_parts = []
        if do_backup and backup_root:
            foot_parts.append(f"备份位置：{backup_root}")
        else:
            foot_parts.append("未创建备份：已清理项可在 Windows 回收站还原")
        if log_path:
            foot_parts.append(f"详细日志：{log_path}")
        foot = tk.Label(outer, text="    ".join(foot_parts), bg=C["BG"], fg=C["MUTED"],
                        font=("Microsoft YaHei UI", 8), anchor="w", justify="left")
        app._reg(foot, bg="BG", fg="MUTED")
        foot.grid(row=3, column=0, sticky="w", pady=(8, 0))

        bar = tk.Frame(outer, bg=C["BG"])
        app._reg(bar, bg="BG")
        bar.grid(row=4, column=0, sticky="e", pady=(10, 0))
        app._btn(bar, "打开所选文件夹", self._open_selected).pack(side="left", padx=(0, 8))
        app._btn(bar, "关闭", w.destroy, bg="ACCENT", fg="BTN_ACTIVE_FG", bold=True).pack(side="left")

    def _menu(self):
        C = self.app.C
        m = tk.Menu(self.w, tearoff=0, bg=C["SURFACE"], fg=C["FG"],
                    activebackground=C["ACTIVE_BG"], activeforeground=C["FG"],
                    bd=1, relief="flat", font=("Microsoft YaHei UI", 9))
        m.add_command(label="📂  打开所在文件夹", command=self._open_selected)
        m.add_command(label="📋  复制完整路径", command=self._copy_selected)
        m.add_command(label="📋  复制失败原因", command=self._copy_reason)
        return m

    def _on_right_click(self, event):
        row = self.tree.identify_row(event.y)
        if not row or row not in self.rows:
            return
        self.tree.selection_set(row)
        m = self._menu()
        try:
            m.tk_popup(event.x_root, event.y_root)
        finally:
            m.grab_release()

    def _on_double_click(self, event):
        row = self.tree.identify_row(event.y)
        if row and row in self.rows:
            self.tree.selection_set(row)
            self._open_selected()

    def _selected(self):
        sel = self.tree.selection()
        if not sel or sel[0] not in self.rows:
            return None, ""
        it, reason = self.rows[sel[0]]
        return it, reason

    def _open_selected(self):
        it, _ = self._selected()
        if it is None:
            messagebox.showinfo("未选择条目", "请先在列表中选择一条失败记录。", parent=self.w)
            return
        target = it.path
        if not os.path.exists(target):
            # 条目已被移动或部分删除时，打开最近的仍存在的上级目录
            p = os.path.dirname(target)
            while p and not os.path.exists(p):
                parent = os.path.dirname(p)
                if parent == p:
                    break
                p = parent
            target = p or target
        self.app._open_path(target)

    def _copy_selected(self):
        it, _ = self._selected()
        if it is None:
            return
        self.app._copy_path(it.path)

    def _copy_reason(self):
        it, reason = self._selected()
        if it is None:
            return
        self.app.root.clipboard_clear()
        self.app.root.clipboard_append(reason)
        self.app.root.update()


class CleanHistoryWindow:
    """清理记录窗口：按次展示每次清理的时间、大小与条目明细，并支持清除历史。"""

    def __init__(self, app):
        self.app = app
        C = app.C
        w = tk.Toplevel(app.root)
        self.w = w
        w.title("清理记录和大小")
        center_window(w, app.root, 1060, 660)
        w.minsize(780, 500)
        w.configure(bg=C["BG"])
        app._reg(w, bg="BG")
        w.transient(app.root)
        w.grab_set()

        outer = tk.Frame(w, bg=C["BG"], padx=14, pady=12)
        app._reg(outer, bg="BG")
        outer.pack(fill="both", expand=True)
        outer.columnconfigure(0, weight=1)
        outer.rowconfigure(1, weight=3, minsize=160)
        outer.rowconfigure(2, weight=2, minsize=140)

        self.summary = ttk.Label(outer, text="", style="Header.TLabel")
        self.summary.grid(row=0, column=0, sticky="w", pady=(0, 8))

        rec_card = tk.Frame(outer, bg=C["SURFACE"], padx=2, pady=2)
        app._reg(rec_card, bg="SURFACE")
        rec_card.grid(row=1, column=0, sticky="nsew", pady=(0, 8))
        rec_card.grid_propagate(False)
        rec_sf = tk.Frame(rec_card, bg=C["SURFACE"])
        app._reg(rec_sf, bg="SURFACE")
        rec_sf.pack(fill="both", expand=True)
        rec_sf.pack_propagate(False)
        cols = ("time", "count", "size", "failed", "backup")
        heads = [("清理时间", 180), ("清理条目", 100), ("清理大小", 120),
                 ("失败/跳过", 100), ("是否备份", 100)]
        tree = ttk.Treeview(rec_sf, columns=cols, show="headings", selectmode="browse")
        for col, (title, width) in zip(cols, heads):
            tree.heading(col, text=title)
            tree.column(col, width=width, anchor="w", stretch=False)
        self.tree = tree
        attach_scrollbars(tree, rec_sf, horizontal=True)
        enable_tree_column_resize(tree)
        tree.bind("<<TreeviewSelect>>", lambda _e: self._show_items())

        det_card = tk.Frame(outer, bg=C["SURFACE"], padx=2, pady=2)
        app._reg(det_card, bg="SURFACE")
        det_card.grid(row=2, column=0, sticky="nsew")
        det_card.grid_propagate(False)
        det_sf = tk.Frame(det_card, bg=C["SURFACE"])
        app._reg(det_sf, bg="SURFACE")
        det_sf.pack(fill="both", expand=True)
        det_sf.pack_propagate(False)
        txt = tk.Text(det_sf, bg=C["SURFACE2"], fg=C["FG"], relief="flat", wrap="none",
                      font=("Consolas", 9), highlightthickness=0, padx=8, pady=6)
        app._reg(txt, bg="SURFACE2", fg="FG")
        self.detail = txt
        attach_scrollbars(txt, det_sf, horizontal=True)

        bar = tk.Frame(outer, bg=C["BG"])
        app._reg(bar, bg="BG")
        bar.grid(row=3, column=0, sticky="e", pady=(10, 0))
        app._btn(bar, "查看条目明细", self._show_items).pack(side="left", padx=(0, 8))
        app._btn(bar, "清除历史", self._clear_history, bg="RED", fg="WHITE").pack(side="left", padx=(0, 8))
        app._btn(bar, "关闭", w.destroy, bg="ACCENT", fg="BTN_ACTIVE_FG", bold=True).pack(side="left")

        self._load()

    def _load(self):
        for iid in self.tree.get_children():
            self.tree.delete(iid)
        recs = self.app.history
        total_size = sum(int(r.get("size", 0)) for r in recs)
        total_count = sum(int(r.get("count", 0)) for r in recs)
        self.summary.configure(
            text=f"共 {len(recs)} 次清理 · 累计释放 {format_size(total_size)} · 共清理 {total_count} 项")
        for idx, r in enumerate(recs):
            iid = f"h{idx}"
            self.tree.insert("", "end", iid=iid, values=(
                r.get("time", ""), str(r.get("count", 0)), format_size(int(r.get("size", 0))),
                str(r.get("failed", 0)), "已备份" if r.get("backup") else "未备份"))
        self.detail.configure(state="normal")
        self.detail.delete("1.0", "end")
        self.detail.insert("end", "选择上方任意一次清理记录，查看本次清理的具体条目与大小。")
        self.detail.configure(state="disabled")
        if recs:
            self.tree.selection_set("h0")

    def _show_items(self):
        sel = self.tree.selection()
        if not sel:
            return
        try:
            rec = self.app.history[int(sel[0][1:])]
        except (ValueError, IndexError):
            return
        self.detail.configure(state="normal")
        self.detail.delete("1.0", "end")
        self.detail.insert(
            "end",
            f"清理时间：{rec.get('time', '')}    清理大小：{format_size(int(rec.get('size', 0)))}    "
            f"条目：{len(rec.get('items', []))}    失败/跳过：{rec.get('failed', 0)}\n"
            f"备份：{rec.get('backup') or '未创建备份（仅可从回收站还原）'}\n"
            + "-" * 100 + "\n")
        for it in rec.get("items", []):
            self.detail.insert(
                "end",
                f"{format_size(int(it.get('size', 0))):>10s}  {it.get('target_name', ''):<14s}  "
                f"{it.get('category', ''):<18s}  {it.get('path', '')}\n")
        failed_items = rec.get("failed_items") or []
        if failed_items:
            self.detail.insert("end", "\n" + "=" * 40 + " 失败/跳过条目（已跳过并继续清理） " + "=" * 40 + "\n")
            for it in failed_items:
                self.detail.insert(
                    "end",
                    f"{format_size(int(it.get('size', 0))):>10s}  {it.get('target_name', ''):<14s}  "
                    f"{it.get('path', '')}\n"
                    f"{'':>12s}原因：{it.get('reason', '未知原因')}\n")
        self.detail.configure(state="disabled")

    def _clear_history(self):
        if not self.app.history:
            messagebox.showinfo("无历史记录", "当前没有清理历史记录。", parent=self.w)
            return
        if not messagebox.askyesno(
                "清除清理历史",
                f"确定清除全部 {len(self.app.history)} 条清理历史吗？\n\n"
                "仅清除历史记录，不会删除已有备份或回收站中的文件。",
                parent=self.w):
            return
        self.app.history = []
        save_clean_history([])
        self.app._update_history_btn()
        self._load()


def main():
    if os.name != "nt":
        print("该程序仅支持 Windows")
        return
    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    main()

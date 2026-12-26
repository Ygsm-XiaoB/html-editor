# -*- coding: utf-8 -*-
"""构建：生成独立编辑器、同步核心到扩展目录、绘制扩展图标、校验产物。

用法：python build.py
依赖：仅标准库；安装了 Pillow 时会顺便重绘扩展图标，未安装则保留现有图标。
"""
import json
import pathlib
import shutil
import sys

BASE = pathlib.Path(__file__).parent
CORE_PATH = BASE / 'editor-core.js'
TPL_PATH = BASE / 'standalone.tpl.html'
OUT_PATH = BASE / 'HTML可视化编辑器.html'
EXT = BASE / 'extension'
PLACEHOLDER = '/*__CORE__*/'

# ---------- 1. 独立编辑器 ----------
CORE = CORE_PATH.read_text(encoding='utf-8')
tpl = TPL_PATH.read_text(encoding='utf-8')
if PLACEHOLDER not in tpl:
    sys.exit(f'[失败] 模板 {TPL_PATH.name} 缺少占位符 {PLACEHOLDER}')
core_safe = CORE.replace('</script', '<\\/script')
out = tpl.replace(PLACEHOLDER, core_safe, 1)
if PLACEHOLDER in out or 'window.__HEDIT__' not in out:
    sys.exit('[失败] 核心代码没有正确嵌入独立编辑器')
OUT_PATH.write_text(out, encoding='utf-8')
print(f'[1] {OUT_PATH.name}  {len(out)} chars')

# ---------- 2. 复制核心到扩展 ----------
EXT.mkdir(exist_ok=True)
shutil.copyfile(CORE_PATH, EXT / 'editor-core.js')
print('[2] extension/editor-core.js 已同步')

# ---------- 3. 图标（可选，需要 Pillow） ----------
ICON_DIR = EXT / 'icons'
ICON_DIR.mkdir(exist_ok=True)
ICON_SIZES = (16, 48, 128)


def make_icon(size: int):
    from PIL import Image, ImageDraw

    img = Image.new('RGBA', (size, size), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    r = max(2, int(size * 0.2))
    d.rounded_rectangle([0, 0, size - 1, size - 1], radius=r, fill=(26, 74, 120, 255))

    # 白色文档轮廓
    m = size * 0.24
    d.rounded_rectangle(
        [m, m * 0.8, size - m, size - m * 0.8],
        radius=max(1, int(size * 0.05)),
        outline=(255, 255, 255, 235),
        width=max(1, int(size * 0.055)),
    )
    # 三条内容线
    lw = max(1, int(size * 0.05))
    for i, frac in enumerate((0.40, 0.53, 0.66)):
        y = size * frac
        x0 = m * 1.5
        x1 = (size - m * 1.5) * (1.0 if i < 2 else 0.72)
        d.line([x0, y, x1, y], fill=(255, 255, 255, 210), width=lw)

    # 金色笔尖（右下）
    px, py = size * 0.70, size * 0.70
    s = size * 0.16
    d.polygon(
        [(px, py + s), (px + s * 0.35, py + s * 0.25), (px + s * 0.75, py + s * 0.65)],
        fill=(186, 140, 56, 255),
    )
    return img


try:
    import PIL  # noqa: F401
except ImportError:
    have_icons = all((ICON_DIR / f'icon{sz}.png').exists() for sz in ICON_SIZES)
    state = '沿用已有图标' if have_icons else '缺少图标文件，请安装 Pillow 后重试（pip install pillow）'
    print(f'[3] 未安装 Pillow，跳过图标重绘；{state}')
else:
    for sz in ICON_SIZES:
        make_icon(sz).save(ICON_DIR / f'icon{sz}.png')
    print('[3] icons/icon16.png, icon48.png, icon128.png 已重绘')

# ---------- 4. 校验 ----------
manifest = json.loads((EXT / 'manifest.json').read_text(encoding='utf-8'))
need = ['editor-core.js', 'content.js', 'background.js'] + list(manifest.get('icons', {}).values())
missing = []
for name in need:
    p = EXT / name
    print(f'    {"OK " if p.exists() else "缺失"} {name}  ({p.stat().st_size if p.exists() else 0} B)')
    if not p.exists():
        missing.append(name)

if missing:
    sys.exit(f'[4] 有文件缺失：{", ".join(missing)}')
if (EXT / 'editor-core.js').read_bytes() != CORE_PATH.read_bytes():
    sys.exit('[4] 扩展核心副本与源文件不一致')
print(f'[4] 校验通过 · 扩展版本 {manifest.get("version", "?")} · 核心 {len(CORE.encode("utf-8"))} B')

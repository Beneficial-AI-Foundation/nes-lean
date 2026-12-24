"""Compare a raw RGB24 screenshot (256x240, 3 bytes a pixel) with the expected test picture.
The expected colours are written here again from the description in GUI/Hello.lean, not taken
from the Lean code. Used by x11-hello.sh. Usage: python3 -I compare-hello.py shot.rgb"""
import sys

W, H = 256, 240
BARS = [(192, 192, 192), (192, 192, 0), (0, 192, 192), (0, 192, 0),
        (192, 0, 192), (192, 0, 0), (0, 0, 192), (0, 0, 0)]


def colour(x, y):
    if x in (0, W - 1) or y in (0, H - 1):
        return (255, 255, 255)
    if y < 160:
        return BARS[x // 32]
    if y < 200:
        return (x, x, x)
    return (x, y, 255 - x)


data = open(sys.argv[1], "rb").read()
if len(data) != W * H * 3:
    sys.exit(f"compare: {len(data)} bytes, expected {W * H * 3} (256x240 RGB24)")
bad = []
for y in range(H):
    for x in range(W):
        i = 3 * (y * W + x)
        got = tuple(data[i:i + 3])
        if got != colour(x, y):
            bad.append((x, y, got, colour(x, y)))
for x, y in [(0, 0), (255, 239), (1, 1), (32, 1), (64, 80), (96, 80), (128, 80), (160, 80),
             (192, 80), (224, 80), (1, 160), (200, 199), (1, 200), (100, 220), (254, 238)]:
    i = 3 * (y * W + x)
    print(f"  ({x:3},{y:3}) screen={tuple(data[i:i + 3])} expected={colour(x, y)}")
if bad:
    print(f"compare: {len(bad)} of {W * H} pixels differ; first: {bad[:5]}")
    sys.exit(1)
print(f"compare: all {W * H} pixels of the 256x240 screenshot equal the expected test picture")

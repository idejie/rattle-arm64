"""Animate the upstream town scene with the Apple Silicon Rust port and FFmpeg."""
from pathlib import Path
from math import cos, sin, pi
import struct
import subprocess as sp
from PIL import Image

root = Path(__file__).resolve().parents[1]
port = root / 'build/bench/aarch64'
frames = root / 'build/town-orbit'
frames.mkdir(exist_ok=True, parents=True)
width, height, count = 640, 360, 73
scene = bytearray(sp.check_output([port / 'ray.bin', 'save', 'town', str(width), str(height)]))
# In the upstream file format the corner is a direction, independent of the eye.
layout = struct.Struct('<HH12h')
assert layout.unpack_from(scene) == (width, height, 5600, 560, 23000,
                                     -13900, 6000, -15900, 15130, 0, -5200, 0, -9000, 0)


def camera(t):
    # Orbit around the island while moving closer and raising the eye.
    angle = 0.26 * t
    c, s = cos(angle), sin(angle)

    def turn(x, y, z):
        return (x*c + z*s, y, z*c - x*s)

    eye = turn(5600*(1-.16*t), 560+1900*t, 23000*(1-.16*t))
    right = turn(15130, 0, -5200)
    center = turn(-6335+1250*t, 1500-1100*t, -18500)
    down = (0, -9000, 0)
    corner = tuple(a - (b+d)/2 for a, b, d in zip(center, right, down))
    return [round(x) for x in (*eye, *corner, *right, *down)]


for i in range(count):
    t = (1 - cos(pi*i/(count-1)))/2
    layout.pack_into(scene, 0, width, height, *camera(t))
    image = sp.check_output([port / 'claim.bin'], input=scene, timeout=60)
    assert image.startswith(b'P6 640 360 255\n')
    (frames / f'{i:03}.ppm').write_bytes(image)
    if i % 12 == 0:
        print(f'Rendered camera view {i}', flush=True)

# Reverse the camera move without repeating either endpoint.
images = []
for i in range(count):
    with Image.open(frames / f'{i:03}.ppm') as image:
        images.append(image.copy())
loop = images + images[-2:0:-1]
loop[0].save(root / 'docs/town.webp', save_all=True, append_images=loop[1:],
             duration=[round((i+1)*1000/18) - round(i*1000/18) for i in range(len(loop))], quality=87, loop=0)
with sp.Popen(['ffmpeg', '-y', '-v', 'error', '-f', 'rawvideo', '-pix_fmt', 'rgb24',
               '-s', '640x360', '-r', '18', '-i', '-', '-c:v', 'libx264', '-crf', '16',
               '-pix_fmt', 'yuv420p', '-movflags', '+faststart', root / 'build/town.mp4'],
              stdin=sp.PIPE) as encoder:
    for image in loop:
        encoder.stdin.write(image.tobytes())
    encoder.stdin.close()
    if encoder.wait():
        raise RuntimeError('Could not encode the town animation')

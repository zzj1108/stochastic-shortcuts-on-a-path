from pathlib import Path
from check import arithmetic
base=Path(__file__).resolve().parents[1]/'papers'
a=['<svg xmlns="http://www.w3.org/2000/svg" width="760" height="165" viewBox="0 0 760 165">']
for h in range(1,25):
 x=6+31*(h-1)
 m=arithmetic(8*h-1)
 p=arithmetic(8*h+1)
 if m+p==0:
  a.append(f'<rect x="{x}" y="6" width="28" height="151" fill="#fae7d6" rx="4"/>')
 for j in range(m+p):
  a.append(f'<rect x="{x+5}" y="{111-j*21}" width="18" height="18" rx="3" fill="{("#00776d" if j<m else "#435e96")}"/>')
 a.append(f'<text x="{x+14}" y="150" text-anchor="middle" font-size="15" font-family="DejaVu Sans" fill="#132f44">{h}</text>')
a.append('<path d="M 4,132 H 752" stroke="#8a9eac" stroke-width="1"/></svg>')
(base/'levels.svg').write_text(''.join(a))

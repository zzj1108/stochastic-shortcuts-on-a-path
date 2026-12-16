"""Draw the three combinatorial patterns, with common scale and separate arc tracks."""
from pathlib import Path
P=Path(__file__).resolve().parents[1]/'papers'
def render():
    body=['<svg xmlns="http://www.w3.org/2000/svg" width="960" height="205" viewBox="0 0 960 205">']
    for i,(label,edges,hub) in enumerate([('H',[(0,1),(0,2),(0,3)],0),('M',[(0,1),(1,2),(1,3)],1),('B',[(0,2),(0,3),(1,3)],None)]):
        body.append(f'<g transform="translate({320*i},0)"><rect x="3" y="5" width="310" height="192" rx="12" fill="#f1f6f8"/>')
        body.append('<path d="M 20 123 H 296" stroke="#60788a" stroke-width="4"/>')
        body.append(f'<text x="20" y="39" fill="#142e47" font-family="DejaVu Sans" font-size="25" font-weight="bold">{label}</text>')
        for (a,b),color in zip(edges,['#106e95','#007263','#b34b24']):
            l,r=53+70*a,53+70*b
            y=123-(r-l)*0.6
            body.append(f'<path d="M {l} 123 C {l} {y} {r} {y} {r} 123" fill="none" stroke="{color}" stroke-width="4.5"/>')
        for j,k in enumerate('axyz' if i<2 else 'abcd'):
            x=53+70*j
            if j==hub:
                body.append(f'<circle cx="{x}" cy="123" r="14" fill="#fff" stroke="#b34b24" stroke-width="3"/>')
            body.append(f'<circle cx="{x}" cy="123" r="7" fill="#142e47"/><text x="{x}" y="169" text-anchor="middle" fill="#142e47" font-family="DejaVu Sans" font-size="25">{k}</text>')
        body.append('</g>')
    body.append('</svg>')
    (P/'layouts.svg').write_text('\n'.join(body)+'\n',encoding='utf8')
if __name__=='__main__':
    render()

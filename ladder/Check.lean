import Lines
set_option autoImplicit false
namespace Ladder
def last : Line := ⟨8,2⟩
def limit : Cut := ⟨8,0,2⟩
def diag : Cut := ⟨0,1,0⟩
def start : Line := ⟨0,0⟩
abbrev Strip := List (Cut × Form)
abbrev Atlas := List (Line × Strip)
def dx (a b : Line) : Line := ⟨b.k-a.k,b.c-a.c⟩
def dy (c d : Cut) : Cut := ⟨d.k-c.k,d.x-c.x,d.c-c.c⟩
def stripEnd (cap : Line) (k : ℤ) (s : Family) (a b : Line) : Cut → Strip → Bool
  | c, [] => decide (c=⟨cap.k,0,cap.c⟩)
  | c,(d,z)::cs =>
    ge k (lower a b (dy c d)) && decide (run ⟨k,a,b,c,d⟩ s X Y=some z) && stripEnd cap k s a b d cs
def atlasEnd (cap : Line) (k : ℤ) (s : Family) : Line → Atlas → Bool
  | a, [] => decide (a=cap)
  | a,(b,w)::bs => ge k (dx a b) && stripEnd cap k s a b diag w && atlasEnd cap k s b bs

def atlasOK := atlasEnd last
def far : Line := ⟨320,2⟩
def anti (a b c d z : ℤ) :=
  6*a*c*z+3*(b*c+a*d)*z*(z-1)+b*d*z*(z-1)*(2*z-1)
def tile (a b : Line) (c d : Cut) (z : Form) (k : ℤ) : ℤ :=
  let f := anti ((d.k-c.k)*k+(d.c-c.c)) (d.x-c.x)
    (2*(z.k*k+z.c)+z.y*((c.k+d.k)*k+c.c+d.c-1)) (2*z.x+z.y*(c.x+d.x))
  f (b.atK k)-f (a.atK k)
def stripe (a b : Line) (k : ℤ) : Cut → Strip → ℤ
  | _,[] => 0
  | c,(d,z)::cs => tile a b c d z k+stripe a b k d cs
def total (k : ℤ) : Line → Atlas → ℤ
  | _,[] => 0
  | a,(b,w)::bs => stripe a b k diag w + total k b bs
end Ladder

import Std
set_option autoImplicit false
namespace PathLaw

/-- Elements of Z[√2] in the basis (1,√2). -/
abbrev Quad := Int × Int
def plus (x y : Quad) : Quad := (x.1+y.1,x.2+y.2)
def neg (x : Quad) : Quad := (-x.1,-x.2)
def sub (x y : Quad) : Quad := plus x (neg y)
def mul (x y : Quad) : Quad := (x.1*y.1+2*x.2*y.2,x.1*y.2+x.2*y.1)
def sm (k : Int) (x : Quad) : Quad := (k*x.1,k*x.2)
def nn (z : Quad) : Bool :=
  if z.1 ≥ 0 then
    if z.2 ≥ 0 then true else decide (2*z.2*z.2 ≤ z.1*z.1)
  else
    if z.2 ≥ 0 then decide (z.1*z.1 ≤ 2*z.2*z.2) else false

/-- For offsets (i,u),(j,v) use i+j, |i-j|, |u-v| and |u+v|. -/
structure Key where
  m : Int
  a : Int
  b : Int
  c : Int
deriving DecidableEq, Repr

def ok (z : Key) : Prop :=
  0≤z.a ∧ 0≤z.b ∧ 0≤z.c ∧ z.a+z.b>0 ∧
  z.m%2=z.a%2 ∧ z.a%2=z.b%2 ∧ z.b%2=z.c%2 ∧
  (z.a%2=1 ∨ (z.m+z.a-z.b-z.c)%4=0)
instance (z : Key) : Decidable (ok z) := by unfold ok;infer_instance

def penalty (p : Int) (z : Key) : Int :=
  if z.a%2=1 then 1 else if (z.m+z.a)%4=2*p then 2 else 0

def gain (z : Key) : Quad := (z.a,z.b+max 0 (min z.a z.b - 2))
def base (p : Int) (z : Key) : Quad :=
  let w := z.b*z.b+z.c*z.c
  (z.m*z.m+z.a*z.a+2*penalty p z-2*w,2*w)
def cost (p : Int) (z : Key) (t : Quad) := sub (base p z) (sm (2*z.m) t)

structure Branch where
  parity : Int
  left : Quad
  right : Quad
  init : Key
  rival : Key
  intercept : Quad
  slope : Quad
deriving Repr

def qe : Key := ⟨1,1,1,1⟩
def ee : Key := ⟨2,0,2,0⟩
def qr : Key := ⟨2,2,0,0⟩
def me : Key := ⟨0,2,2,0⟩
def mv : Key := ⟨1,3,3,1⟩
def te : Key := ⟨1,1,3,1⟩
def tv : Key := ⟨2,2,4,0⟩

def e0 : Branch := ⟨0,(0,0),(2,-1),qe,me,(0,1),(2,1)⟩
def e1 : Branch := ⟨0,(2,-1),(-2,2),qe,ee,(4,3),(-10,-7)⟩
def e2 : Branch := ⟨0,(-2,2),(7,-4),ee,me,(0,0),(4,3)⟩
def e3 : Branch := ⟨0,(7,-4),(2,0),ee,mv,(6,-1),(0,1)⟩
def o0 : Branch := ⟨1,(0,0),(4,-2),qe,te,(2,2),(0,0)⟩
def o1 : Branch := ⟨1,(4,-2),(-4,4),qr,qe,(-6,-4),(10,7)⟩
def o2 : Branch := ⟨1,(-4,4),(2,0),qr,tv,(2,2),(0,0)⟩
def table : List Branch := [e0,e1,e2,e3,o0,o1,o2]
/-- t is twice the folded phase. The slope score equals 2λ. -/
def weight (r : Branch) (t : Quad) :=
  mul (-4,3) (plus (sm 2 r.intercept) (mul r.slope t))
def gap (r : Branch) (z : Key) (t : Quad) :=
  sub (cost r.parity z t) (cost r.parity r.init t)
def bonus (r : Branch) (z : Key) := sub (gain z) (gain r.init)
def margin (r : Branch) (z : Key) (t : Quad) :=
  sub (gap r z t) (mul (weight r t) (bonus r z))

def audit (r : Branch) (z : Key) : Bool :=
  nn (gap r z r.left) && nn (gap r z r.right) &&
  nn (margin r z r.left) && nn (margin r z r.right) &&
  (decide (z=r.init) || nn (sub (plus (gap r z r.left) (gap r z r.right))
                                  (sub r.right r.left)))

def endpoint (r : Branch) (t : Quad) : Bool :=
  nn t && nn (sub (2,0) t) && nn (weight r t) &&
    nn (sub (3,0) (weight r t)) && decide (margin r r.rival t = (0,0))
def header (r : Branch) : Bool :=
  endpoint r r.left && endpoint r r.right &&
  nn (sub (sm 10 (sub r.right r.left)) (1,0)) &&
  nn (sub (sm 3 (bonus r r.rival)) (1,0)) &&
  decide (ok r.init ∧ ok r.rival)
def col (m a b c : Nat) : Key := ⟨(m:Int)-2,a,b,c⟩
def slab (m : Nat) : Bool :=
  (List.range 6).all fun a =>
    (List.range 8).all fun b =>
      (List.range 3).all fun c =>
        let z := col m a b c
        if ok z then table.all (fun r => audit r z) else true

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem headers : table.all header = true := by decide +kernel
theorem slab0 : slab 0 = true := by decide +kernel
theorem slab1 : slab 1 = true := by decide +kernel
theorem slab2 : slab 2 = true := by decide +kernel
theorem slab3 : slab 3 = true := by decide +kernel
theorem slab4 : slab 4 = true := by decide +kernel
theorem slab5 : slab 5 = true := by decide +kernel
theorem slab6 : slab 6 = true := by decide +kernel

theorem audited {r : Branch} (hr : r ∈ table) {z : Key} (hz : ok z)
    (hm : -2 ≤ z.m ∧ z.m ≤ 4) (ha : z.a ≤ 5) (hb : z.b ≤ 7) (hc : z.c ≤ 2) :
    audit r z = true := by
  have work (m : Nat) (h : m<7) : slab m=true := by
    have : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
    rcases this with h|h|h|h|h|h|h <;> subst m
    exact slab0
    exact slab1
    exact slab2
    exact slab3
    exact slab4
    exact slab5
    exact slab6
  have p := hz.1; have q := hz.2.1; have s := hz.2.2.1
  have u := work (z.m+2).toNat (by omega)
  unfold slab at u
  have v := List.all_eq_true.mp u z.a.toNat (List.mem_range.mpr (by omega))
  have w := List.all_eq_true.mp v z.b.toNat (List.mem_range.mpr (by omega))
  have x := List.all_eq_true.mp w z.c.toNat (List.mem_range.mpr (by omega))
  have eq : col (z.m+2).toNat z.a.toNat z.b.toNat z.c.toNat = z := by
    cases z
    simp only [col,Key.mk.injEq] at *
    omega
  simp only [eq,if_pos hz] at x
  exact List.all_eq_true.mp x r hr

#print axioms audited
end PathLaw

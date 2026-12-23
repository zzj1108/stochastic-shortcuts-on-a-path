import P608
open Paths Q601 Price604
namespace Local609
set_option autoImplicit false
set_option maxHeartbeats 20000000
def fee (x : Int) : Int := if x=5 then 0 else fac x
def pct (t : Int) : Int := if t=5 then 1 else 0
def common (a b c : Int) := fee a+fee b+fee c
def bill (x y p q a b c : Int) :=
  fee (x+p)+fee (y+q)+fee (x+q)+fee (y+p)+2*common a b c
def rest (x y p q : Int) :=
  if x=5 ∨ y=5 ∨ ((x=4 ∨ y=4) ∧ p+q=1) then 0 else fac x+fac y
def slack (x y p q a b c : Int) :=
  3*bill x y p q a b c-4*(x+y)+8*(p+q)+fac x+fac y+8*(x*y)-
    10*((x+y)*(p+q))-4*common a b c
def correct (x y p q a b c o : Int) :=
  3*bill x y p q a b c+120*o-6*(fac x+fac y)-6*((x+y)*(p+q))-60*(p+q)+
    60*(b*(p+q))-120*b+44*fac b-6*(fac a+fac b+fac c)-280*pct b
def flipCount (x y p q : Int) : Int :=
  if (x=4 ∨ y=4) ∧ p+q=1 then 1 else 0
def occurs (i a b c : Int) : Int := if a=i ∨ b=i ∨ c=i then 1 else 0
def claim (x y p q a b c o : Int) : Prop :=
  (0≤rest x y p q ∧ 3*rest x y p q≤slack x y p q a b c) ∧
  ((b=0 ∨ b=1 ∨ b=5) → 0≤correct x y p q a b c o) ∧
  (fac x+fac y=20*(pct x+pct y)+12*flipCount x y p q+rest x y p q) ∧
  (pct (x+p)+pct (y+q)+pct (x+q)+pct (y+p)=2*(pct x+pct y)+flipCount x y p q) ∧
  (20*occurs 4 a b c+8*occurs 3 a b c+3*rest x y p q≤slack x y p q a b c) ∧
  ((b=0 ∨ b=1 ∨ b=5) → correct x y p q a b c o=0 →
    flipCount x y p q+2*(p*q)=p+q-b*(p+q)+2*(b*(p*q)) ∧ 0≤b*(p*q) ∧ b*(p*q)≤p*q)
instance decClaim (x y p q a b c o : Int) : Decidable (claim x y p q a b c o) := by
  unfold claim;infer_instance
def run (k : Int) (g : Int → Bool) := (List.range (k.toNat+1)).all (fun t => g t)
theorem read {k t : Int} {g : Int → Bool} (h : run k g=true) (s : 0≤t) (e : t≤k) :
    g t=true := by
  have a := List.all_eq_true.mp h t.toNat (List.mem_range.mpr (by omega))
  simpa only [Int.toNat_of_nonneg s] using a
def test (p q : Int) : Bool :=
  run (5-p-q) fun x => run (5-p-q-x) fun y =>
  run (5-p-q-x-y) fun a => run (5-p-q-x-y-a) fun b =>
  decide (claim x y p q a b (5-p-q-x-y-a-b) 1)
theorem table : run 1 (fun p => run 1 (test p))=true := by decide +kernel
theorem localBound (x y p q a b c o : Int)
    (x0 : 0≤x) (y0 : 0≤y) (p0 : 0≤p) (q0 : 0≤q)
    (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (p1 : p≤1) (q1 : q≤1) (shape : x+y+p+q+a+b+c=5*o) (z : o=0 ∨ o=1) :
    claim x y p q a b c o := by
  rcases z with m|m
  · have : x=0 := by omega
    have : y=0 := by omega
    have : p=0 := by omega
    have : q=0 := by omega
    have : a=0 := by omega
    have : b=0 := by omega
    have : c=0 := by omega
    subst_vars; decide
  have h := read (read table p0 p1) q0 q1
  unfold test at h
  have v := read (read (read (read h x0 (by omega)) y0 (by omega)) a0 (by omega)) b0 (by omega)
  rw [m,show c=5-p-q-x-y-a-b by omega]
  exact of_decide_eq_true v

-- print checks
#print axioms read
#print axioms table
#print axioms localBound
end Local609

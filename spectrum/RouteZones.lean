import RouteSplit
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace PathLaw
open Shortcuts

private theorem farL {w p x : Nat} (h : away w p x) (a : x<p) : x+w<p := by
  unfold away at h;omega
private theorem farR {w p x : Nat} (h : away w p x) (a : p≤x) : p+w<x := by
  unfold away at h;omega

theorem cases_ideal {a b c d x y l m h : Nat}
    (ha : close h l a) (hb : close h (l+2*m) b)
    (hc : close h l c) (hd : close h (l+2*m) d)
    (hm : 10*h+10≤m) (good : cutAway h l m x y) (_xy : x<y) :
    cross a b c d x y l m = ideal a b c d x y l m := by

  unfold cutAway at good
  let C := micro a c (delta b d)
  let E := micro b d (delta a c)
  have wc : C≤2*h := by dsimp [C,micro];unfold close at ha hc;omega
  have we : E≤2*h := by dsimp [E,micro];unfold close at hb hd;omega
  change increment (extraTip a b x y) (extraTip c d x y) (blockTip l C x y)
      (blockTip (l+2*m) E x y) =
    region l m (delta (b-a) (d-c)) (delta (b+a) (d+c)) C E x y
  unfold region blockTip

  obtain ⟨ax,bx,_,_,by',cy,diag⟩ := good
  have coldY (z : y<l+m) := coldBoth (x:=x) (y:=y) ha hb hc hd hm (Or.inl (farL by' z))
  have coldX (z : ¬x<l+m) := coldBoth (x:=x) (y:=y) ha hb hc hd hm (Or.inr (Or.inl (farR bx (by omega))))
  have active (r : l+m≤y) (p : x<l+m) (q : x+m≤y) (i j : Nat) (hi : i≤2*h) (hj : j≤2*h) :=
    activeBoth (x:=x) (y:=y) ha hb hc hd hm (farR by' r) (farL bx p) (farR diag q) ax cy i j hi hj
  by_cases X : x<l
  · rw [if_pos X]
    by_cases Y : y<l
    · rw [if_pos Y,if_neg (by omega : ¬(x<l ∧ l≤y)),if_neg (by omega : ¬(x<l+2*m ∧ l+2*m≤y))]
      obtain ⟨p,q⟩ := coldY (by omega)
      simp only [p,q,increment,Nat.max_self,Nat.mul_zero,Nat.sub_zero]
    rw [if_neg Y,if_pos (by omega : x<l ∧ l≤y)]
    by_cases Z : y<l+m
    · rw [if_pos Z,if_neg (by omega : ¬(x<l+2*m ∧ l+2*m≤y))]
      obtain ⟨p,q⟩ := coldY Z
      rw [p,q];unfold increment;omega
    rw [if_neg Z]
    by_cases V : y<l+2*m
    · rw [if_pos V,if_neg (by omega : ¬(x<l+2*m ∧ l+2*m≤y))]
      rw [active (by omega) (by omega) (by omega) _ _ wc (Nat.zero_le _),if_pos (by omega : x<l ↔ y<l+2*m)]
    · rw [if_neg V,if_pos (by omega : x<l+2*m ∧ l+2*m≤y)]
      rw [active (by omega) (by omega) (by omega) _ _ wc we,if_neg (by omega : ¬(x<l ↔ y<l+2*m))]
  rw [if_neg X,if_neg (by omega : ¬(x<l ∧ l≤y))]
  by_cases M : x<l+m
  · rw [if_pos M]
    by_cases V : y<l+2*m
    · rw [if_pos V,if_neg (by omega : ¬(x<l+2*m ∧ l+2*m≤y))]
      by_cases Z : x+m≤y
      · rw [if_pos Z,active (by omega) M Z _ _ (Nat.zero_le _) (Nat.zero_le _),if_neg (by omega : ¬(x<l ↔ y<l+2*m))]
      · obtain ⟨p,q⟩ := coldBoth (x:=x) (y:=y) ha hb hc hd hm (Or.inr (Or.inr (farL diag (by omega))))
        simp only [if_neg Z,p,q,increment,Nat.max_self,Nat.mul_zero,Nat.sub_zero]
    · rw [if_neg V,if_pos (by omega : x<l+2*m ∧ l+2*m≤y)]
      rw [active (by omega) M (by omega) _ _ (Nat.zero_le _) we,if_pos (by omega : x<l ↔ y<l+2*m)]
  obtain ⟨p,q⟩ := coldX M
  rw [if_neg M,p,q]
  by_cases T : x<l+2*m ∧ l+2*m≤y
  · simp only [if_pos T];unfold increment;omega
  · simp only [if_neg T,increment,Nat.max_self,Nat.mul_zero,Nat.sub_zero]

theorem exact_region {n h l m : Nat} (a b c d x y : Fin n)
    (ha : close h l a.val) (hc : close h l c.val)
    (hb : close h (l+2*m) b.val) (hd : close h (l+2*m) d.val)
    (hm : 10*h+10≤m) (g : cutAway h l m x.val y.val) :
    joined a b c d x y=ideal a.val b.val c.val d.val x.val y.val l m := by
  by_cases xy : x.val<y.val
  · have e := g
    obtain ⟨u,_,v,w,_,z,_⟩ := g
    have weaken {i j : Nat} (A : away (4*h+4) i j) : away h i j := by
      unfold away at *;omega
    rw [core_point a b c d x y ha hc hb hd hm (weaken u) (weaken w) (weaken v) (weaken z) xy]
    exact cases_ideal ha hb hc hd hm e xy
  · rw [joined,if_neg (show ¬x<y from xy)]
    unfold ideal region;(repeat' split) <;> omega
#print axioms exact_region
end PathLaw

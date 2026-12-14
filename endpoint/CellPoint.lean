import JointGain
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Shortcuts.Cell
def cost (a b x y : Nat) := (x-a)+(a-x)+1+(b-y)+(y-b)
def xx (a b x y : Nat) := if x≤a ∧ b≤y then 1 else 0
def yl (a b x y : Nat) := if (a<x ∧ x≤a+(b-a-1)/2) ∧ b≤y then 1 else 0
def yr (a b x y : Nat) := if x≤a ∧ b-(b-a-1)/2≤y ∧ y<b then 1 else 0
def ii (a b x y : Nat) := if a<x ∧ y<b ∧ x+(b-a+1)/2≤y then 1 else 0

def comparison (o i u v x l r t : Nat) : Prop :=
  o+x=v+l ∧ i+t=v+l ∧ u+t=o+r ∧ u+x=i+r

private theorem algebra (a b x y : Nat) (hab : a+4≤b) (hxy : x<y) :
    let D := y-x
    let O := cost a b x y
    let I := cost (a+1) (b-1) x y
    let U := cost a (b-1) x y
    let V := cost (a+1) b x y
    comparison (min D (min O U)) (min D (min I U)) (min D (min O I))
      (min D (min U V)) (xx a b x y) (yl a b x y) (yr a b x y) (ii a b x y) := by

  let O := cost a b x y
  let D := y-x
  let I := cost (a+1) (b-1) x y
  let U := cost a (b-1) x y
  let V := cost (a+1) b x y
  change comparison (min D (min O U)) (min D (min I U)) (min D (min O I))
      (min D (min U V)) _ _ _ _
  unfold xx yl yr ii
  by_cases hx : x≤a
  · by_cases hy : b≤y
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have i : I=O+2 := by unfold I O cost; omega
      have u : U=O+1 := by unfold U O cost; omega
      have v : V=O+1 := by unfold V O cost; omega
      have gap : O<D := by unfold O D cost; omega
      clear hx hy
      unfold comparison
      omega
    · by_cases ht : b-(b-a-1)/2≤y
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
        have i : I=O := by unfold I O cost; omega
        have u : U+1=O := by unfold U O cost; omega
        have v : V=O+1 := by unfold V O cost; omega
        have gap : O≤D := by unfold O D cost; omega
        clear hx hy
        unfold comparison
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have i : I=O := by unfold I O cost; omega
        have u : U+1=O := by unfold U O cost; omega
        have v : V=O+1 := by unfold V O cost; omega
        have gap : D<O := by unfold O D cost; omega
        clear hx hy
        unfold comparison
        omega
  · by_cases hy : b≤y
    · by_cases ht : x≤a+(b-a-1)/2
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        have i : I=O := by unfold I O cost; omega
        have u : U=O+1 := by unfold U O cost; omega
        have v : V+1=O := by unfold V O cost; omega
        have gap : O≤D := by unfold O D cost; omega
        clear hx hy
        unfold comparison
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have i : I=O := by unfold I O cost; omega
        have u : U=O+1 := by unfold U O cost; omega
        have v : V+1=O := by unfold V O cost; omega
        have gap : D<O := by unfold O D cost; omega
        clear hx hy
        unfold comparison
        omega
    · by_cases ht : x+(b-a+1)/2≤y
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have i : I+2=O := by unfold I O cost; omega
        have u : U+1=O := by unfold U O cost; omega
        have v : V+1=O := by unfold V O cost; omega
        have gap : O≤D+1 := by unfold O D cost; omega
        clear hx hy
        unfold comparison
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have i : I+2=O := by unfold I O cost; omega
        have u : U+1=O := by unfold U O cost; omega
        have v : V+1=O := by unfold V O cost; omega
        have gap : D+1<O := by unfold O D cost; omega
        clear hx hy
        unfold comparison
        omega

variable {n : Nat}
def dist (e f : Chord n) := relax (relax pathDist e.1 e.2) f.1 f.2
def oriented (e f : Chord n) (x y : Fin n) :=
  if x<y then dist e f x y else 0

private theorem via (a b x y : Fin n) (h : a.val≤b.val) (hxy : x.val<y.val) :
    relax pathDist a b x y = min (y.val-x.val) (cost a.val b.val x.val y.val) := by
  unfold relax pathDist cost
  omega

private theorem reduce (a b c d x y : Fin n)
    (hab : a.val≤b.val) (hcd : c.val≤d.val)
    (hac : pathDist a c≤1) (hbd : pathDist b d≤1) (hxy : x.val<y.val) :
    oriented (a,b) (c,d) x y =
    min (y.val-x.val) (min (cost a.val b.val x.val y.val) (cost c.val d.val x.val y.val)) := by
  unfold oriented
  rw [if_pos (show x<y from hxy)]
  change relax (relax pathDist a b) c d x y = _
  rw [nearby_pair _ _ _ _ _ _ hac hbd, via _ _ _ _ hab hxy, via _ _ _ _ hcd hxy]
  omega

theorem point (a b c d x y : Fin n) (h : a.val+4≤b.val)
    (hc : c.val=a.val+1) (hd : d.val=b.val-1) :
    comparison (oriented (a,b) (a,d) x y) (oriented (c,d) (a,d) x y)
      (oriented (a,b) (c,d) x y) (oriented (a,d) (c,b) x y)
      (xx a.val b.val x.val y.val) (yl a.val b.val x.val y.val)
      (yr a.val b.val x.val y.val) (ii a.val b.val x.val y.val) := by
  by_cases hxy : x<y
  · have hh : x.val<y.val := hxy
    rw [reduce a b a d x y (by omega) (by omega) (by unfold pathDist;omega) (by unfold pathDist;omega) hh,
      reduce c d a d x y (by omega) (by omega) (by unfold pathDist;omega) (by unfold pathDist;omega) hh,
      reduce a b c d x y (by omega) (by omega) (by unfold pathDist;omega) (by unfold pathDist;omega) hh,
      reduce a d c b x y (by omega) (by omega) (by unfold pathDist;omega) (by unfold pathDist;omega) hh,hc,hd]
    exact algebra _ _ _ _ h hh
  · have hh : y.val≤x.val := Nat.le_of_not_gt hxy
    simp only [oriented,if_neg hxy]
    unfold xx yl yr ii
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    unfold comparison; decide
#print axioms point
end Shortcuts.Cell

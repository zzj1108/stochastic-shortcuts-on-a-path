import CellPoint
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Shortcuts.Cell
private theorem sumAdd {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x+g x)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem total_conservation {n : Nat} (a b : Fin n → Fin n → Nat)
    (f g : Nat → Nat → Nat)
    (h : ∀ x y, (if x<y then a x y else 0)+f x.val y.val =
                (if x<y then b x y else 0)+g x.val y.val) :
    total a + prefixSum n (fun x => prefixSum n (f x)) =
    total b + prefixSum n (fun x => prefixSum n (g x)) := by
  let build (d : Fin n → Fin n → Nat) (u : Nat → Nat → Nat) :=
    ((List.finRange n).map fun x =>
      ((List.finRange n).map fun y => (if x<y then d x y else 0)+u x.val y.val).sum).sum
  have expand (d : Fin n → Fin n → Nat) (u : Nat → Nat → Nat) :
      build d u = total d + prefixSum n (fun x => prefixSum n (u x)) := by
    unfold build total
    simp only [sumAdd]
    congr 1
    have inner (x : Fin n) := fin_to_prefix n (u x.val)
    simp only [inner]
    exact fin_to_prefix n (fun x => prefixSum n (u x))
  rw [←expand a f,←expand b g]
  simp only [build,h]

private theorem rectangle {n : Nat} (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    prefixSum n (fun x => prefixSum n (fun y => if P x ∧ Q y then 1 else 0)) =
    prefixSum n (fun x => if P x then 1 else 0) * prefixSum n (fun y => if Q y then 1 else 0) := by
  let C := prefixSum n (fun y => if Q y then 1 else 0)
  have row (x : Nat) : prefixSum n (fun y => if P x ∧ Q y then 1 else 0) =
      C*(if P x then 1 else 0) := by
    by_cases hx : P x <;> simp [hx,C,prefix_const]
  simp only [row]
  rw [prefix_scale,Nat.mul_comm]

def area (n : Nat) (f : Nat → Nat → Nat) :=
  prefixSum n (fun x => prefixSum n (f x))
def tri (m : Nat) := prefixSum m (fun i => i)

theorem twice_tri (m : Nat) : tri m+tri m=m*(m-1) := by
  have rev := prefix_rev m (fun i => i)
  unfold tri
  conv => lhs; lhs; rw [←rev]
  rw [←prefix_plus,←prefix_const]
  exact prefix_ext (fun i hi => by omega)

theorem triangle (a b n : Nat) (hab : a+4≤b) (hb : b<n) :
    area n (ii a b) = tri ((b-a)/2) := by
  let s := (b-a+1)/2
  let m := (b-a)/2
  have row (x : Nat) : prefixSum n (ii a b x) = if a<x then b-(x+s) else 0 := by
    by_cases h : a<x
    · rw [if_pos h]
      have eq : prefixSum n (fun y => if y<b then 1 else 0) =
          prefixSum n (ii a b x) + prefixSum n (fun y => if y<min b (x+s) then 1 else 0) := by
        rw [←prefix_plus]
        apply prefix_ext
        intro y _
        unfold ii; dsimp [s]
        split <;> split <;> split <;> omega
      rw [prefix_less,prefix_less] at eq
      omega
    · unfold ii; simp only [h,false_and,↓reduceIte,prefix_const,Nat.mul_zero]
  unfold area
  simp only [row]
  have hn : n=a+1+m+(n-(a+1+m)) := by dsimp [m];omega
  conv => lhs; rw [hn,prefix_split,prefix_split]
  have empty (k : Nat) (f : Nat → Nat) (h : ∀ i, i<k → f i=0) : prefixSum k f=0 := by
    have e : prefixSum k f=prefixSum k (fun _ => 0) := prefix_ext h
    rw [e,prefix_const,Nat.mul_zero]
  rw [empty (a+1) _ (by intro i hi;rw [if_neg (by omega)]),
      empty (n-(a+1+m)) _ (by intro i hi; dsimp [s,m]; split <;> omega),Nat.zero_add,Nat.add_zero]
  change _ = prefixSum m (fun i => i)
  rw [←prefix_rev m (fun i => i)]
  apply prefix_ext
  intro i _
  dsimp [s,m];rw [if_pos (by omega)]
  omega

theorem areas (a b n : Nat) (h : a+4≤b) (hn : n=a+b+1) :
    let w := a+1
    let t := (b-a-1)/2
    area n (xx a b)=w*w ∧ area n (yl a b)=t*w ∧ area n (yr a b)=t*w ∧
      area n (ii a b)=tri ((b-a)/2) := by
  have le : prefixSum n (fun x => if x≤a then 1 else 0)=a+1 := by
    rw [show (fun x : Nat => if x≤a then 1 else 0)=(fun x => if x<a+1 then 1 else 0) by
      funext x; split <;> split <;> omega,prefix_less]
    omega
  have ge : n-b=a+1 := by omega
  refine ⟨?_,?_,?_,triangle _ _ _ h (by omega)⟩
  · unfold area xx
    rw [rectangle (fun x => x≤a) (fun y => b≤y),le,prefix_ge,ge]
  · unfold area yl
    rw [rectangle (fun x => a<x ∧ x≤a+(b-a-1)/2) (fun y => b≤y),prefix_between,prefix_ge,ge]
    congr 1
    omega
  · let t := (b-a-1)/2
    have cnt : prefixSum n (fun y => if b-t≤y ∧ y<b then 1 else 0) = t := by
      rw [show (fun y => if b-t≤y ∧ y<b then 1 else 0) =
        (fun y => if b-t-1<y ∧ y≤b-1 then 1 else 0) by
          funext y; dsimp [t];split <;> split <;> omega,prefix_between]
      dsimp [t];omega
    unfold area yr
    rw [rectangle (fun x => x≤a) (fun y => b-t≤y ∧ y<b),le,cnt,Nat.mul_comm]

variable {n : Nat}
private theorem cheap (e f : Chord n) : total (dist e f) ≤ total (@pathDist n) := by
  have hb := totalShift (dist e f) pathDist 0 (fun x y => by
    have i : dist e f x y ≤ relax pathDist e.1 e.2 x y := Nat.min_le_left _ _
    have j : relax pathDist e.1 e.2 x y ≤ pathDist x y := Nat.min_le_left _ _
    omega)
  simpa using hb

private theorem compare (e f u v : Chord n) (g h : Nat → Nat → Nat)
    (p : ∀ x y, oriented e f x y + g x.val y.val = oriented u v x y + h x.val y.val) :
    (profile u v).joint + area n g = (profile e f).joint + area n h := by
  have eq : total (dist e f) + area n g = total (dist u v) + area n h :=
    total_conservation (dist e f) (dist u v) g h p
  have o := cheap e f
  have i := cheap u v
  change total (@pathDist n)-total (dist u v)+_ = total (@pathDist n)-total (dist e f)+_
  omega

theorem four_gains (a b c d : Fin n) (h : a.val+4≤b.val) (hn : n=a.val+b.val+1)
    (hc : c.val=a.val+1) (hd : d.val=b.val-1) :
    let O := (a,b)
    let I := (c,d)
    let U := (a,d)
    let V := (c,b)
    let X := (a.val+1)*(a.val+1)
    let Y := ((b.val-a.val-1)/2)*(a.val+1)
    let Z := tri ((b.val-a.val)/2)
    (profile U V).joint+X=(profile O U).joint+Y ∧
    (profile U V).joint+Z=(profile I U).joint+Y ∧
    (profile O U).joint+Z=(profile O I).joint+Y ∧
    (profile I U).joint+X=(profile O I).joint+Y := by
  have k (x y : Fin n) := point a b c d x y h hc hd
  obtain ⟨ex,el,er,ei⟩ := areas a.val b.val n h hn
  have A := compare (a,b) (a,d) (a,d) (c,b) (xx a.val b.val) (yl a.val b.val) (fun x y => (k x y).1)
  have B := compare (c,d) (a,d) (a,d) (c,b) (ii a.val b.val) (yl a.val b.val) (fun x y => (k x y).2.1)
  have C := compare (a,b) (c,d) (a,b) (a,d) (ii a.val b.val) (yr a.val b.val) (fun x y => (k x y).2.2.1)
  have D := compare (a,b) (c,d) (c,d) (a,d) (xx a.val b.val) (yr a.val b.val) (fun x y => (k x y).2.2.2)
  rw [ex,el] at A
  rw [ei,el] at B
  rw [ei,er] at C
  rw [ex,er] at D
  exact ⟨A,B,C,D⟩

#print axioms four_gains
#print axioms twice_tri
end Shortcuts.Cell

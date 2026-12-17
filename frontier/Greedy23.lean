import Support23
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}

open Finset

def End23 (u : Trio) (x : ℝ) := ∃ i, x=(u i).1 ∨ x=(u i).2
def Four23 (u : Trio) (r : ℝ) : Prop :=
  ∃ a b c d : ℝ, End23 u a ∧ End23 u b ∧ End23 u c ∧ End23 u d ∧
    a+r<b ∧ b+r<c ∧ c+r<d

theorem first23 (u : Trio) (P : ℝ→Prop) (g : ∃ x, End23 u x ∧ P x) :
    ∃ a, End23 u a ∧ P a ∧ ∀ x, End23 u x → P x → a≤x := by
  classical
  let s := (univ.image (fun i=>(u i).1) ∪ univ.image (fun i=>(u i).2)).filter P
  have f (x : ℝ) : x∈s ↔ End23 u x ∧ P x := by
    simp only [s,mem_filter,mem_union,mem_image,mem_univ,true_and,End23,exists_or]
    simp only [eq_comm]
  have t : s.Nonempty:=by obtain ⟨x,h⟩:=g;exact ⟨x,(f x).mpr h⟩
  obtain ⟨a,ha,b⟩:=exists_min_image s id t
  exact ⟨a,((f a).mp ha).1,((f a).mp ha).2,fun x hx px=>b x ((f x).mpr ⟨hx,px⟩)⟩

theorem end_box23 (h : u∈box 3) (g : End23 u x) : 0≤x ∧ x≤1 := by
  obtain ⟨i,d⟩:=g
  obtain ⟨l,m,n⟩:=valid_of_mem h i
  rcases d with rfl|rfl
  · exact ⟨l,m.trans n⟩
  · exact ⟨l.trans m,n⟩

def Slab23 (a x r : ℝ) := a≤x ∧ x≤a+r

theorem greedy23 (h : u∈box 3) (z : 0≤r) (k : ¬Four23 u r) :
    ∃ a b c, 0≤a ∧ a≤b ∧ b≤c ∧ c≤1 ∧
      ∀ x, End23 u x → Slab23 a x r ∨ Slab23 b x r ∨ Slab23 c x r := by
  obtain ⟨a,ha,_,ma⟩:=first23 u (fun _=>True) ⟨_,⟨0,Or.inl rfl⟩,trivial⟩
  obtain ⟨l,e⟩:=end_box23 h ha
  by_cases q : ∃ x, End23 u x ∧ a+r<x
  case neg =>
    exact ⟨a,a,a,l,le_rfl,le_rfl,e,fun x hx=>Or.inl ⟨ma x hx trivial,
      le_of_not_gt (fun w=>q ⟨x,hx,w⟩)⟩⟩
  obtain ⟨b,hb,ab,mb⟩:=first23 u (fun x=>a+r<x) q
  have ab0 : a≤b:=by linarith
  by_cases t : ∃ x, End23 u x ∧ b+r<x
  case neg =>
    refine ⟨a,b,b,l,ab0,le_rfl,(end_box23 h hb).2,?_⟩
    intro x hx
    rcases le_or_gt x (a+r) with o|o
    · exact Or.inl ⟨ma x hx trivial,o⟩
    · exact Or.inr (Or.inl ⟨mb x hx o,le_of_not_gt (fun w=>t ⟨x,hx,w⟩)⟩)
  obtain ⟨c,hc,bc,mc⟩:=first23 u (fun x=>b+r<x) t
  refine ⟨a,b,c,l,ab0,by linarith,(end_box23 h hc).2,?_⟩
  intro x hx
  rcases le_or_gt x (a+r) with o|o
  · exact Or.inl ⟨ma x hx trivial,o⟩
  rcases le_or_gt x (b+r) with f|f
  · exact Or.inr (Or.inl ⟨mb x hx o,f⟩)
  · exact Or.inr (Or.inr ⟨mc x hx f,le_of_not_gt (fun w=>k ⟨a,b,c,x,ha,hb,hc,hx,ab,bc,w⟩)⟩)

def snap23 (a b c r x : ℝ) := if x≤a+r then a else if x≤b+r then b else c

theorem snap_ok23 (m : a≤b) (n : b≤c) (h : Slab23 a x r ∨ Slab23 b x r ∨ Slab23 c x r) :
    Site23 a b c (snap23 a b c r x) ∧ |snap23 a b c r x-x|≤r := by
  unfold Slab23 at h
  unfold snap23
  split
  · refine ⟨Or.inl rfl,abs_le.mpr ?_⟩
    rcases h with f|f|f <;> constructor <;> linarith
  · split
    · refine ⟨Or.inr (Or.inl rfl),abs_le.mpr ?_⟩
      rcases h with f|f|f <;> constructor <;> linarith
    · refine ⟨Or.inr (Or.inr rfl),abs_le.mpr ?_⟩
      rcases h with f|f|f <;> constructor <;> linarith

theorem snap_mono23 (m : a≤b) (n : b≤c) (g : x≤y) :
    snap23 a b c r x≤snap23 a b c r y := by
  unfold snap23
  repeat' first | split | linarith

theorem compress23 (h : u∈box 3) (z : 0≤r) (k : ¬Four23 u r) :
    ∃ v∈box 3, Three23 v ∧ dist v u≤r := by
  obtain ⟨a,b,c,l,m,n,w,f⟩:=greedy23 h z k
  let s:=snap23 a b c r
  let v : Trio:=fun i=>(s (u i).1,s (u i).2)
  have d (x : ℝ) (hx : End23 u x) : Site23 a b c (s x) ∧ |s x-x|≤r := snap_ok23 m n (f x hx)
  have bounds (x : ℝ) (hx : End23 u x) : 0≤s x ∧ s x≤1 := by
    rcases (d x hx).1 with t|t|t <;> rw [t] <;> constructor <;> linarith
  refine ⟨v,mem_of_valid (fun i=>?_),⟨a,b,c,l,m,n,w,fun i=>?_⟩,(dist_pi_le_iff z).mpr (fun i=>?_)⟩
  · exact ⟨(bounds _ ⟨i,Or.inl rfl⟩).1,snap_mono23 m n (valid_of_mem h i).2.1,
      (bounds _ ⟨i,Or.inr rfl⟩).2⟩
  · exact ⟨(d _ ⟨i,Or.inl rfl⟩).1,(d _ ⟨i,Or.inr rfl⟩).1⟩
  · rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨(d _ ⟨i,Or.inl rfl⟩).2,(d _ ⟨i,Or.inr rfl⟩).2⟩

#print axioms greedy23
#print axioms compress23
end
end LimitPath

import Cover24
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}

def first24 (h r : ℝ) := -(h+r)/2
def second24 (h r : ℝ) := -(h-r)/2
def try24 (h r : ℝ) : Trio := fun i=>
  if i=0 then arm (first24 h r) else if i=1 then arm (second24 h r) else arm h

theorem trial_local24 (hp : SmallP p) (z : 0≤r) (g : r≤V*p) :
    Localized (try24 (V*p) r) p := by
  have b:=mul_le_of_le_one_left hp.1.le param.2.2.2.2.2
  have q0 (i : Fin 3) : valid (try24 (V*p) r i) ∧ radius (try24 (V*p) r i)≤60*p := by
    unfold try24 first24 second24
    split
    · apply arm_ok hp;rw [abs_le];constructor <;> linarith
    split
    · apply arm_ok hp;rw [abs_le];constructor <;> linarith
    · apply arm_ok hp;rw [abs_le];constructor <;> linarith
  exact ⟨mem_of_valid fun i=>(q0 i).1,fun i=>(q0 i).2⟩

theorem trial_cap24 (hp : SmallP p) (z : 0≤r) (g : r≤V*p) (l : r≤s) :
    try24 (V*p) r∈Cap24 s := by
  have h0:=trial_local24 hp z g
  have b0 : A≤B+first24 (V*p) r:=(valid_of_mem h0.1 0).2.1
  have c0 : B+first24 (V*p) r≤B+V*p:=by unfold first24;linarith
  refine ⟨h0.1,slabs24 b0 c0 ?_⟩
  rintro x0 ⟨i,hi|hi⟩
  · have a0 : (try24 (V*p) r i).1=A:=by unfold try24;repeat' first | split | rfl
    rw [hi,a0]
    exact Or.inl ⟨le_rfl,le_add_of_nonneg_right (z.trans l)⟩
  · rw [hi]
    have d : i=0 ∨ i=1 ∨ i=2:=by omega
    rcases d with rfl|rfl|rfl
    · exact Or.inr (Or.inl ⟨le_rfl,le_add_of_nonneg_right (z.trans l)⟩)
    · refine Or.inr (Or.inl ?_)
      change Slab23 (B+first24 (V*p) r) (B+second24 (V*p) r) s
      unfold Slab23 first24 second24
      constructor <;> linarith
    · exact Or.inr (Or.inr ⟨le_rfl,le_add_of_nonneg_right (z.trans l)⟩)

theorem trial_exact24 (z : 0≤r) (g : r≤V*p) :
    excess (try24 (V*p) r) p=p*(aa+bb)/2*(V*p-r)^2 := by
  have f (x y : ℝ) : fee (arm x) (arm y)=0 :=
    aligned ((arm_dt _).trans (arm_dz _).symm) ((arm_dt _).trans (arm_dz _).symm)
  have a0 : try24 (V*p) r 0=arm (first24 (V*p) r):=rfl
  have b0 : try24 (V*p) r 1=arm (second24 (V*p) r):=rfl
  have c0 : try24 (V*p) r 2=arm (V*p):=rfl
  rw [decompose]
  simp only [err,fees,spanV,midV,a0,b0,c0,f,arm_dt,arm_dz,first24,second24]
  rw [sorted_axis (V*p) (show -(V*p+r)/2≤ -(V*p-r)/2 by linarith)
    (show -(V*p-r)/2≤V*p by linarith)]
  ring

theorem realize24 (hp : SmallP p) (z : 0≤r) :
    ∃ u∈Cap24 r, Localized u p ∧ excess u p=price24 p r := by
  rcases le_total r (V*p) with g|g
  · refine ⟨_,trial_cap24 hp z g le_rfl,trial_local24 hp z g,?_⟩
    rw [trial_exact24 z g,price24,max_eq_right (sub_nonneg.mpr g)]
  · have n:=mul_nonneg param.2.2.2.2.1.le hp.1.le
    refine ⟨_,trial_cap24 hp n le_rfl g,trial_local24 hp n le_rfl,?_⟩
    rw [trial_exact24 n le_rfl,price24,max_eq_left (sub_nonpos.mpr g),sub_self]

#print axioms trial_exact24
#print axioms realize24
end
end LimitPath

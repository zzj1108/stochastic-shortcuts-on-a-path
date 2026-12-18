import Model
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
open Finset

/-- A pigeonhole version of distinct representatives. -/
theorem representatives {ι α : Type} [Nonempty α] [DecidableEq ι] [DecidableEq α]
    (c : ι→Finset α) (s : Finset ι) (h : ∀ i∈s,s.card ≤ (c i).card) :
    ∃ f : ι→α, (∀ i∈s, f i ∈ c i) ∧ Set.InjOn f (↑s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>Classical.arbitrary α,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi] at h
    obtain ⟨f,hf,g⟩ := ih (fun j hj=>le_trans (Nat.le_succ _) (h j (mem_insert_of_mem hj)))
    have p : (s.image f).card < (c i).card :=
      lt_of_le_of_lt card_image_le (h i (mem_insert_self ..))
    obtain ⟨x,hx,hz⟩ := Finset.exists_mem_not_mem_of_card_lt_card p
    let F := fun j=>if j=i then x else f j
    have a : F i=x := if_pos rfl
    have b (j : ι) (hj : j∈s) : F j=f j :=
      if_neg (fun (eq : j=i)=>hi (eq ▸ hj))
    refine ⟨F,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with eq|m
      · rw [eq,a];exact hx
      · rw [b j m];exact hf j m
    · rw [coe_insert,Set.injOn_insert (show i∉(↑s : Set ι) from hi)]
      constructor
      · intro j hj l hl e
        rw [b j hj,b l hl] at e
        exact g hj hl e
      · rintro ⟨j,hj,e⟩
        rw [b j hj,a] at e
        exact hz (mem_image.mpr ⟨j,hj,e⟩)

variable {m n r k : ℕ}
def low (m : ℕ) (x : ℝ) : ℕ := ⌊(m:ℝ)*x⌋₊
def choices (m r : ℕ) (e : Edge) : Finset (ℕ × ℕ) :=
  Ico (low m e.1) (low m e.1+r) ×ˢ Ico (low m e.2+r+1) (low m e.2+2*r+1)

theorem count (m r : ℕ) (e : Edge) : (choices m r e).card = r*r := by
  rw [choices,card_product,Nat.card_Ico,Nat.card_Ico]
  congr 1 <;> omega

theorem within {x : ℝ} {i : ℕ} (hx : 0≤x) (hy : x≤1) (hn : n=m+2*r+1)
    (a : low m x≤ i) (b : i≤low m x+2*r) :
    i<n ∧ |pt n i-x|≤(2*(r:ℝ)+2)/n := by
  have H : (n:ℝ)=m+2*(r:ℝ)+1 := by exact_mod_cast hn
  have N : (0:ℝ)<n := by rw [H];positivity
  have p : (low m x:ℝ) ≤ m*x := Nat.floor_le (by positivity)
  have q : (m:ℝ)*x < low m x+1 := Nat.lt_floor_add_one _
  have l : low m x ≤ m := by
    exact_mod_cast p.trans (mul_le_of_le_one_right (Nat.cast_nonneg m) hy)
  have A : (low m x:ℝ)≤ i := by exact_mod_cast a
  have B : (i:ℝ)≤low m x+2*(r:ℝ) := by exact_mod_cast b
  refine ⟨by omega,?_⟩
  rw [pt,div_sub' N.ne',abs_div,abs_of_pos N,div_le_div_iff_of_pos_right N,abs_le,H]
  have t := Nat.cast_nonneg (α:=ℝ) r
  constructor <;> nlinarith

theorem distinct_grid {u : Layout k} (hu : u∈box k) (hr : k≤r*r) (hn : 2*r+1≤n) :
    ∃ v : Plan n k, Legal v ∧ dist (draw v) u ≤ (2*(r:ℝ)+2)/n := by
  let m := n-(2*r+1)
  have N : n=m+2*r+1 := by unfold m;omega
  obtain ⟨f,hf,g⟩ := representatives (fun i=>choices m r (u i)) Finset.univ (by
    intro i _;simp only [card_univ,Fintype.card_fin,count];exact hr)
  have props (i : Fin k) : (f i).1<n ∧ (f i).2<n ∧ (f i).1+1<(f i).2 ∧
      |pt n (f i).1-(u i).1| ≤ (2*(r:ℝ)+2)/n ∧
      |pt n (f i).2-(u i).2| ≤ (2*(r:ℝ)+2)/n := by
    have t := hf i (mem_univ i)
    simp only [choices,mem_product,mem_Ico] at t
    have a : low m (u i).1 ≤ low m (u i).2 :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (hu.2 i) (Nat.cast_nonneg _))
    have x := within (i:=(f i).1) (x:=(u i).1) (hu.1.1 i).1 (hu.1.2 i).1 N t.1.1 (by omega)
    have y := within (i:=(f i).2) (x:=(u i).2) (hu.1.1 i).2 (hu.1.2 i).2 N (by omega) (by omega)
    exact ⟨x.1,y.1,by omega,x.2,y.2⟩
  let v : Plan n k := fun i=>(⟨(f i).1,(props i).1⟩,⟨(f i).2,(props i).2.1⟩)
  refine ⟨v,⟨?_,fun i=>(props i).2.2.1⟩,?_⟩
  · intro i j h
    exact g (mem_univ i) (mem_univ j) (congrArg (fun e : Shortcuts.Chord n=>(e.1.val,e.2.val)) h)
  · apply (dist_pi_le_iff (by positivity : (0:ℝ)≤(2*(r:ℝ)+2)/n)).mpr
    intro i
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    exact (props i).2.2.2
#print axioms representatives
#print axioms distinct_grid
end
end LimitPath

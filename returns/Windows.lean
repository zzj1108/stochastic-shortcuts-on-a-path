import Fractions
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Fractions
structure Chain (N m : ℕ) where
  point : ℕ → Pair
  good : ∀ i, i≤m → point i∈box N
  inc : ∀ i j, i<j → j≤m → ratio (point i) < ratio (point j)

theorem chain (N : ℕ) (hn : 2≤N) :
    ∃ m, N^2 ≤ 4*(m+1) ∧ Nonempty (Chain N m) := by
  have c := count N hn
  have hp : 0<N^2 := pow_pos (by omega) _
  let m := (grid N).card-1
  have e : (grid N).card=m+1 := by unfold m;omega
  let f := (grid N).orderEmbOfFin e
  have w (i : ℕ) : ∃ p : Pair, ∀ h : i≤m, p∈box N ∧ ratio p=f ⟨i,Nat.lt_succ_of_le h⟩ := by
    by_cases h : i≤m
    · obtain ⟨p,good,eq⟩ := mem_image.mp ((grid N).orderEmbOfFin_mem e ⟨i,Nat.lt_succ_of_le h⟩)
      exact ⟨p,fun _ => ⟨(mem_filter.mp good).1,eq⟩⟩
    · exact ⟨(1,1),fun k=>False.elim (h k)⟩
  choose p d using w
  refine ⟨m,by omega,⟨p,fun i h=>(d i h).1,?_⟩⟩
  intro i j l h
  rw [(d _ (l.le.trans h)).2,(d _ h).2]
  apply f.strictMono;exact l

def lin (a : Pair) (x : ℝ) := (a.2:ℝ)*x-a.1*(1-x)
def mix (a b : Pair) : Pair := (2*a.1+b.1,2*a.2+b.2)
def mid (a b : Pair) : Pair := (a.1+b.1,a.2+b.2)
variable {a b : Pair} {N K : ℕ}
theorem between (h : a∈box N) : 0<ratio a ∧ ratio a<1 := by
  obtain ⟨⟨h₁,_⟩,h₂,_⟩ := in_box h
  have l : 0<a.1 := h₁
  have r : 0<a.2 := h₂
  unfold ratio
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))⟩

theorem sign (h : a∈box N) (x : ℝ) :
    (lin a x<0 ↔ x<ratio a) ∧ (0<lin a x ↔ ratio a<x) := by
  have l : 0<a.1 := (in_box h).1.1
  unfold lin ratio
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> constructor <;> intro k <;> linarith only [k]

theorem zero (h : a∈box N) : lin a (ratio a)=0 := by
  have s := sign h (ratio a)
  exact le_antisymm (le_of_not_gt (fun d=>(lt_irrefl _ (s.2.mp d))))
    (le_of_not_gt (fun d=>lt_irrefl _ (s.1.mp d)))

theorem mix_box (h : a∈box N) (j : b∈box N) : mix a b∈box (3*N) := by
  have l := in_box h; have r := in_box j
  simp only [mix,box,mem_product,mem_Icc];omega

theorem combination (a b : Pair) (x : ℝ) :
    lin (mix a b) x=2*lin a x+lin b x := by
  simp [mix,lin];ring

theorem middle (ha : a∈box N) (hb : b∈box N) (h : ratio a<ratio b) :
    ratio a<ratio (mid a b) ∧ ratio (mid a b)<ratio b := by
  have s : mid a b∈box (2*N) := by
    have l := in_box ha;have r := in_box hb
    simp only [mid,box,mem_product,mem_Icc];omega
  have eq (x : ℝ) : lin (mid a b) x=lin a x+lin b x := by simp [mid,lin];ring
  constructor
  · rw [←(sign s _).1,eq,zero ha,zero_add]; exact (sign hb _).1.mpr h
  · rw [←(sign s _).2,eq,zero hb,add_zero]; exact (sign ha _).2.mpr h

def anchor (K : ℕ) : Profile := ⟨6*K^2,9*K^2,8*K^2⟩
def rival (K : ℕ) (a b : Pair) : Profile :=
  ⟨3*(2*K^2-a.1*b.1),3*(3*K^2+(a.1*b.2+a.2*b.1)),8*K^2-3*(a.2*b.2)⟩

/-- Integer payoffs w₁,w₂,w₃ shared by all states of the same size. -/
def symmetricGame (H : ℕ) (v : Profile) :=
  ∃ i j k : ℕ, i≤j ∧ j≤k ∧ k≤H ∧ v=⟨3*i,3*j,k⟩

theorem anchor_game (K : ℕ) : symmetricGame (8*K^2) (anchor K) :=
  ⟨2*K^2,3*K^2,8*K^2,by omega,by omega,le_rfl,by unfold anchor;congr 1 <;> ring⟩

theorem prod_le {a b : ℕ} (ha : a≤K) (hb : b≤K) : a*b≤K^2 :=
  (Nat.mul_le_mul ha hb).trans_eq (pow_two K).symm

theorem rival_game (ha : a∈box K) (hb : b∈box K) :
    symmetricGame (8*K^2) (rival K a b) := by
  obtain ⟨⟨_,a₁⟩,_,a₂⟩ := in_box ha
  obtain ⟨⟨_,b₁⟩,_,b₂⟩ := in_box hb
  have i := prod_le a₁ b₂;have j := prod_le a₂ b₁;have k := prod_le a₂ b₂
  exact ⟨2*K^2-a.1*b.1,3*K^2+(a.1*b.2+a.2*b.1),8*K^2-3*(a.2*b.2),by omega,by omega,by omega,rfl⟩

theorem difference (ha : a∈box K) (hb : b∈box K) (x : ℝ) :
    (anchor K).gain x-(rival K a b).gain x=3*x*lin a x*lin b x := by
  obtain ⟨⟨_,a₁⟩,_,a₂⟩ := in_box ha
  obtain ⟨⟨_,b₁⟩,_,b₂⟩ := in_box hb
  have i := prod_le a₁ b₁; have j := prod_le a₂ b₂
  have k : a.1*b.1≤2*K^2 := by omega
  have l : 3*(a.2*b.2)≤8*K^2 := by omega
  simp only [anchor,rival,Profile.gain,lin,Nat.cast_sub k,Nat.cast_sub l,Nat.cast_mul]
  push_cast
  ring

def spike (N : ℕ) (a b : Pair) := rival (3*N) (mix a b) (mix b a)

theorem outside (ha : a∈box N) (hb : b∈box N) (h : ratio a<ratio b)
    {x : ℝ} (hx : 0<x) (out : x≤ratio a ∨ ratio b≤x) :
    (spike N a b).gain x < (anchor (3*N)).gain x := by
  apply sub_pos.mp
  rw [spike,difference (mix_box ha hb) (mix_box hb ha),combination,combination]
  rw [mul_assoc]
  apply mul_pos (by positivity)
  rcases out with u|u
  · have i : lin a x≤0 := le_of_not_gt fun d => (not_lt.mpr u) ((sign ha x).2.mp d)
    have j := (sign hb x).1.mpr (u.trans_lt h)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have i := (sign ha x).2.mpr (h.trans_le u)
    have j : 0≤lin b x := le_of_not_gt fun d => (not_lt.mpr u) ((sign hb x).1.mp d)
    exact mul_pos (by linarith) (by linarith)

theorem inside (ha : a∈box N) (hb : b∈box N) (h : ratio a<ratio b) :
    (anchor (3*N)).gain (ratio (mid a b)) < (spike N a b).gain (ratio (mid a b)) := by
  have e := middle ha hb h
  have p := (between ha).1.trans e.1
  have t := (sign ha _).2.mpr e.1
  have s : mid a b∈box (2*N) := by
    have l := in_box ha;have r := in_box hb
    simp only [mid,box,mem_product,mem_Icc];omega
  have eq : lin a (ratio (mid a b))+lin b (ratio (mid a b))=0 := by
    rw [← zero s]
    generalize ratio (mid a b)=x
    simp [mid,lin];ring
  apply sub_neg.mp
  rw [spike,difference (mix_box ha hb) (mix_box hb ha),combination,combination]
  exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith)) (by linarith)

end Fractions
end Reentry

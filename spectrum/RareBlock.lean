import RareMass
import ResultBridge
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Finset
noncomputable section
namespace PathLaw
theorem window_lower {o : Bool} {rs : List Branch} {a b e d y : ℝ} {m n k : ℕ}
    (hp : Partition rs a b) (hs : ∀ r ∈ rs, r∈rows o)
    (ha : 0≤a) (hb : b≤2) (he : 0≤e) (hu : e≤1) (hy : y≤R) (hd : d=1 ∨ d= -1)
    (hm : m≤n) (hn : n≤2^k) :
    ((n:ℝ)-m)*branchMass rs d y 0 ≤
    (∑ i ∈ Ico m n, window rs d y e (phase (shift o) i)) +
    rs.length*(2*e*n+2*(64*(k:ℝ)+8)) := by
  induction hp with
  | nil => simp [branchMass,window]
  | @cons a b r rs q h rest ih =>
    have hh := trimmed_error (r:=r) (by linarith) ((part_bound rest).trans hb) he d y (shift o)
    have x := (abs_le.mp (hh n k hn)).1
    have z := (abs_le.mp (hh m k (hm.trans hn))).2
    have g := ih (fun i hi => hs _ (List.mem_cons_of_mem _ hi)) (by linarith) hb
    have mm : (m:ℝ)≤n := by exact_mod_cast hm
    have l := mul_le_mul_of_nonneg_left (mass_loss (hs r (by simp)) he hu hy hd)
      (sub_nonneg.mpr mm)
    simp only [branchMass,window,List.map_cons,List.sum_cons,sum_add_distrib,
      List.length_cons,Nat.cast_add,Nat.cast_one] at g ⊢
    rw [sum_Ico_eq_sub _ hm]
    linarith only [x,z,g,l,show 0≤e*m by positivity]

def blockErr (k : ℕ) := 4*(2*(101*error)+2*(64*(k:ℝ)+8))

theorem block_one {m n k : ℕ} (hm : m≤n) (half : n≤2*m) (hn : n≤2^k)
    (big : cutoff≤n) (large : 101*error≤n) (o : Bool) {d y : ℝ}
    (hy : y≤R) (hd : d=1 ∨ d= -1) (f : ℕ→ℝ)
    (pos : ∀ i, 0≤f i)
    (win : ∀ i∈Ico m n, d*scaled probability o i<d*y → 1≤f i) :
    ((n:ℝ)-m)*branchMass (rows o) d y 0 ≤ (∑ i∈Ico m n, f i)+blockErr k := by
  let e := 101*error/n
  have np : 0<(n:ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0<cutoff) big)
  have en := nonneg_constants.2.2.2
  have ep : 0<e := by unfold e;positivity
  have e1 : e≤1 := (div_le_one np).mpr large
  have v := window_lower (spans o) (o:=o) (fun _ x=>x) le_rfl le_rfl ep.le e1 hy hd hm hn
  refine v.trans (add_le_add (sum_le_sum ?_) ?_)
  · intro i hi
    rcases one_window (spans o) ep d y (phase (shift o) i) with z|⟨z,_,r,hr,h⟩
    · rw [z];exact pos i
    rw [z];apply win i hi
    have u := (mem_Ico.mp hi).1
    have g : n≤size o i := by unfold size;omega
    obtain ⟨fr⟩ := makeFrame o i (big.trans g)
    obtain ⟨rt,rp⟩ := row_ok i hr
    have q := big.trans g;unfold cutoff at q
    have pw : 100*(error/size o i)<e := by
      have gh : (n:ℝ)≤size o i := by exact_mod_cast g
      unfold e;rw [←mul_div_assoc]
      exact (div_le_div_of_nonneg_left (by positivity) np gh).trans_lt
        ((div_lt_div_iff_of_pos_right np).mpr (by linarith))
    obtain ⟨lo,up,side⟩ := belongs h
    have a : |scaled probability o i-F r (phase (shift o) i)|<e :=
      graph_approx fr (correct _ (by omega)) rt rp lo up ep pw
    rw [abs_lt] at a
    rcases hd with rfl|rfl <;> linarith only [a.1,a.2,side]
  · have a : ((rows o).length:ℝ)≤4 := by cases o <;> norm_num [rows,oddRows,evenRows]
    rw [mul_assoc 2 e,show e*(n:ℝ)=101*error by unfold e;field_simp]
    unfold blockErr
    exact mul_le_mul_of_nonneg_right a (by positivity)

theorem admissible_small {y : ℝ} (hy : y≤R) (o : Bool) : admissible (rows o) y := by
  intro r hr
  rcases slopes hr with p|p|⟨_,e⟩
  · left;linarith
  · left;linarith
  · right;rw [e,atom];linarith [rb.1]
end PathLaw

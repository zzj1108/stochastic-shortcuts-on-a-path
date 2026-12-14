import ScaledPell
import Normalization
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter Topology
noncomputable section
namespace Shortcuts.Spectrum

/-- The real first transition obtained from a global integral certificate. -/
def Threshold (n : ℕ) (p : ℝ) : Prop :=
  ∃ (a b : Profile) (L H : ℕ), FirstCertificate n a b L H ∧ p=(L:ℝ)/((L:ℝ)+H)

theorem exact_bonus {z w t : ℕ} (h : w≤z) (hz : z%2=1)
    (hw : w%2=1) (ht : t%2=1) :
    4*(bonus z w t:ℝ) = ((t:ℝ)*w+1)*(t*((z:ℝ)-w)) := by
  have odd : t*w%2=1 := by rw [Nat.mul_mod,ht,hw]
  have eq : 4*bonus z w t = (t*w+1)*(t*(z-w)) := by
    obtain ⟨a,ha⟩ : ∃ a, t*w+1=2*a := ⟨(t*w+1)/2,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, z-w=2*b := ⟨(z-w)/2,by omega⟩
    unfold bonus
    rw [ha,hb,show 2*a*(t*(2*b))=4*(a*(t*b)) by ring]
    omega
  have e := congrArg (fun x : ℕ => (x:ℝ)) eq
  push_cast [Nat.cast_sub h] at e
  exact e

def value (z w t : ℕ) : ℝ := (loss t:ℝ)/((loss t:ℝ)+bonus z w t)

theorem normalized_value (i t : ℕ) (ht : 3≤t) (ho : t%2=1) :
    scaledRate (Z i) (W i) t = (W i:ℝ)^2 * value (Z i) (W i) t := by
  obtain ⟨h,hw,_,oz,ow,_⟩ := parameters i
  apply normalize (by exact_mod_cast (by omega : 0<W i)) (by exact_mod_cast (by omega : 0<t))
  · rw [eq_sub_iff_add_eq]
    exact_mod_cast (oddSquare t ho).symm
  · exact exact_bonus (by omega) oz ow ho

theorem prescribed_limit (α C : ℝ) (ha : 1<α) (hb : α<2) (hc : 0<C) :
    ∃ (n : ℕ → ℕ) (p : ℕ → ℝ), StrictMono n ∧ (∀ i, Threshold (n i) (p i)) ∧
      Tendsto (fun i => (n i:ℝ)^α * p i) atTop (𝓝 C) := by
  let β := 2/α-1
  have ha0 : 0<α := by linarith
  have b0 : 0<β := by
    unfold β
    exact sub_pos.mpr ((lt_div_iff₀ ha0).mpr (by linarith))
  have b1 : β<1 := by
    have h : 2/α<2 := (div_lt_iff₀ ha0).mpr (by linarith)
    unfold β
    linarith
  have he : (1+β)*α=2 := by
    unfold β
    rw [show 1+(2/α-1)=2/α by ring,div_mul_cancel₀ _ ha0.ne']
  let w := fun i => (W i:ℝ)
  let z := fun i => (Z i:ℝ)
  let c := coefficient α C
  let T := fun i => roundOdd (c * w i ^ β)
  let t := fun i => (T i:ℝ)
  let n := fun i => stations (Z i) (W i) (T i)
  let p := fun i => value (Z i) (W i) (T i)
  have hw' (i : ℕ) : i<W i := by have := (parameters i).1; omega
  have pw : ∀ i, 0<w i := fun i => by
    dsimp [w]
    exact_mod_cast Nat.zero_lt_of_lt (hw' i)
  have pz : ∀ i, 0≤z i := fun i => Nat.cast_nonneg _
  have good (i : ℕ) : 3≤T i ∧ T i%2=1 := oddOK _
  have pt : ∀ i, 0<t i := fun i => by
    have := (good i).1
    dsimp [t]
    exact_mod_cast (by omega : 0<T i)
  have hw : Tendsto w atTop atTop := by
    refine tendsto_atTop_mono (f:=fun i:ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    dsimp [w]
    exact_mod_cast (hw' i).le
  have hz : Tendsto (fun i => z i / w i) atTop (𝓝 (Real.sqrt 2)) := by
    apply ratio_sqrt hw pw pz
    intro i
    have g := (parameters i).2.2.2.2.2
    unfold Pell.norm at g
    have f : z i*z i - 2*(w i*w i) = -1 := by
      dsimp [w,z]
      exact_mod_cast g
    nlinarith
  have hr := rounding_scale hw pw b0 b1 (coefficient_pos (α:=α) hc)
  have hsmall : Tendsto (fun i => t i/w i) atTop (𝓝 0) := hr.2.2
  have hgood : ∀ᶠ i in atTop, Threshold (n i) (p i) := by
    filter_upwards [hsmall.eventually_lt_const (by norm_num : (0:ℝ)<1/2000000)] with i hi
    have ll := (div_lt_iff₀ (pw i)).mp hi
    have rr : 2000000*t i ≤ w i := by linarith
    have room : 2000000*T i ≤ W i := by
      dsimp [t,w] at rr
      exact_mod_cast rr
    obtain ⟨a,b,cert⟩ := scaled i (T i) (good i).1 (good i).2 room
    exact ⟨a,b,_,_,cert,rfl⟩
  have hfin : Tendsto (fun i => (n i:ℝ)^α * p i) atTop (𝓝 C) := by
    have r := real_limit ha0 b0 hc he pw pz pt hw hr.1 hz hr.2.1
    refine r.congr' (Eventually.of_forall fun i => ?_)
    dsimp only [n,p,z,w,t,stations]
    push_cast
    rw [normalized_value i (T i) (good i).1 (good i).2,←mul_assoc,div_mul_cancel₀]
    exact pow_ne_zero _ (pw i).ne'
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono (f:=fun i:ℕ => i) ?_ tendsto_id
    intro i
    have := (good i).1
    have := Nat.le_mul_of_pos_left (Z i+W i) (by omega : 0<T i)
    have := hw' i
    dsimp [n,stations]
    omega
  obtain ⟨φ,hφ,hnφ⟩ := strictMono_subseq_of_tendsto_atTop hn
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hgood)
  refine ⟨fun i => n (φ (i+M)),fun i => p (φ (i+M)),?_,?_,?_⟩
  · intro i j ij
    exact hnφ (Nat.add_lt_add_right ij M)
  · exact fun i => hM (i+M) (by omega)
  · exact hfin.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat M))

#print axioms prescribed_limit
end Shortcuts.Spectrum

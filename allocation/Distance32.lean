import Price32
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace LimitPath
noncomputable section
namespace Spread32

def Close (u v : Table) (d : ℝ) : Prop :=
  |u.a-v.a|≤d ∧ |u.b-v.b|≤d ∧ |u.c-v.c|≤d ∧ |u.ab-v.ab|≤d ∧
  |u.ac-v.ac|≤d ∧ |u.bc-v.bc|≤d ∧ |u.abc-v.abc|≤d

def Bracket (v : Table) (d : ℝ) :=
  let f := fun q : ℝ => -102818/10^6-d ≤ q ∧ q ≤ -102328/10^6+d
  f (A v) ∧ f (B v) ∧ f (C v)

def Test (v : Table) :=
  -102289/10^6 ≤ A v ∧ B v ≤ -103795/10^6 ∧ -102330/10^6 ≤ C v ∧ C v ≤ -102329/10^6

variable {u v : Table} {d e x y z t : ℝ}

theorem slope_diff {a b c ab ac bc abc l m n lm ln mn lmn : ℝ}
    (ha : |a-l|≤d) (hb : |b-m|≤d) (hc : |c-n|≤d)
    (hab : |ab-lm|≤d) (hac : |ac-ln|≤d) (hbc : |bc-mn|≤d) (hu : |abc-lmn|≤d) :
    |slope a b c ab ac bc abc - slope l m n lm ln mn lmn| ≤ 2*d := by
  have g : 0 ≤ d := (abs_nonneg _).trans ha
  rw [show slope a b c ab ac bc abc - slope l m n lm ln mn lmn =
      (1-P)*((1-P)*(a-l)+P*((ab-lm)-(b-m))) +
      P*((1-P)*((ac-ln)-(c-n))+P*((abc-lmn)-(bc-mn))) by unfold slope;ring]
  simp only [abs_le] at ha hb hc hab hac hbc hu
  apply convex_abs p_unit <;> apply convex_abs p_unit <;> rw [abs_le] <;> constructor <;> linarith

theorem widen {a b : ℝ} (h : -102818/10^6-e ≤ b ∧ b ≤ -102328/10^6+e)
    (k : |a-b|≤2*d) : -102818/10^6-(e+2*d) ≤ a ∧ a ≤ -102328/10^6+(e+2*d) := by
  rw [abs_le] at k
  constructor <;> linarith

theorem Bracket.extend (h : Bracket v e) (k : Close u v d) : Bracket u (e+2*d) := by
  obtain ⟨a,b,c,ab,ac,bc,w⟩:=k
  exact ⟨widen h.1 (slope_diff a b c ab ac bc w),widen h.2.1 (slope_diff b a c ab bc ac w),
    widen h.2.2 (slope_diff c a b ac bc ab w)⟩

theorem base_diff (h : Close u v d) : |basePrice u - basePrice v| ≤ d := by
  obtain ⟨a,b,c,ab,ac,bc,w⟩:=h
  have m : 0 ≤ d:=(abs_nonneg _).trans a
  simp only [abs_le] at a b c ab ac bc w
  unfold basePrice bill P
  rw [abs_le]
  constructor <;> linarith only [a,b,c,ab,ac,bc,w,m]

theorem compare_lin (h : Band x y z t) (hb : Bracket u e) (hw : Test v) (he : 0≤e) :
    37/10^6*t-3*e*t ≤ lin u x y z - lin v x y z := by
  obtain ⟨hx,hy,hxz,hzy,ht,_⟩:=h
  obtain ⟨⟨_,a⟩,⟨b,_⟩,⟨c,f⟩⟩:=hb
  obtain ⟨j,k,l,m⟩:=hw
  have a₀ : A u - A v ≤ -39/10^6+e:=by linarith only [a,j]
  have b₀ : 977/10^6-e ≤ B u - B v:=by linarith only [b,k]
  have s:=mul_le_mul_of_nonpos_right a₀ hx
  have r:=mul_le_mul_of_nonneg_right b₀ hy
  have n : -(489/10^6)*y + (2/10^6)*x - e*t ≤ (C u - C v)*z := by
    rcases le_total 0 z with p|p
    · have g : -489/10^6-e ≤ C u-C v:=by linarith only [c,m]
      linarith only [mul_le_mul_of_nonneg_right g p,mul_le_mul_of_nonneg_left (show z≤t by linarith) he,hzy,hx]
    · have g : C u-C v ≤ 2/10^6+e:=by linarith only [f,l]
      linarith only [mul_le_mul_of_nonpos_right g p,mul_le_mul_of_nonneg_left (show -t≤z by linarith) he,hxz,hy,hx]
  unfold lin
  linarith only [s,r,n,ht,hy,hx,mul_nonneg he (show 0≤t by linarith),congrArg (fun u : ℝ => e*u) ht]

#print axioms base_diff
#print axioms compare_lin
end Spread32
end
end LimitPath

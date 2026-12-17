import Triple22
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

def T (n : ℕ) := (n+4)/10
def L (n : ℕ) := (n-1)/6-T n
def R (n : ℕ) := (n-1)/3-2*T n-L n

theorem fits {n : ℕ} (hn:7≤n) :
    1≤T n ∧ L n+2*T n+R n=(n-1)/3 ∧ 3*(L n+2*T n+R n)<n := by
  unfold R L T;omega

def test (n t l r : ℤ) :=
  392*(t*(t+1)*(2*t+1)+6*((l+r)*t^2+l*r*(2*t-1)))-6*n^2*(n-9)
def poly (n t l r q : ℤ) :=
  test (30*q+n) (3*q+t) (2*q+l) (2*q+r)
def c₁ (p : ℤ→ℤ) := -11*p 0+18*p 1-9*p 2+2*p 3
def c₂ (p : ℤ→ℤ) := 6*p 0-15*p 1+12*p 2-3*p 3
def c₃ (p : ℤ→ℤ) := -p 0+3*p 1-3*p 2+p 3
def good (p : ℤ→ℤ) := 0<p 0 ∧ 0≤c₁ p ∧ 0≤c₂ p ∧ 0≤c₃ p

theorem coeff (n t l r q : ℤ) :
    let p:=poly n t l r
    6*p q=6*p 0+q*c₁ p+q^2*c₂ p+q^3*c₃ p := by
  dsimp only [c₁,c₂,c₃,poly,test];ring

theorem check30 : ∀ i : Fin 30, let b:=i.val+7
    1≤T b ∧ T b≤(b-1)/6 ∧ good (poly b (T b) (L b) (R b)) := by
  unfold good
  decide +kernel

theorem check_all (n : ℕ) (hn:7≤n) : 0<test n (T n) (L n) (R n) := by
  let q:=(n-7)/30
  let i:Fin 30:=⟨(n-7)%30,by omega⟩
  let b:=i.val+7
  have j : n=30*q+b:=by unfold b i q;simp only;omega
  have eqT : T n=3*q+T b:=by unfold T;omega
  have eqL : L n=2*q+L b:=by unfold L T;omega
  have eqR : R n=2*q+R b:=by unfold R L T;omega
  let p:=poly b (T b) (L b) (R b)
  have u : good p := (check30 i).2.2
  obtain ⟨a,c,d,f⟩:=u
  have hh: 0<p (q:ℤ):= by
    have e : 6*p q=6*p 0+q*c₁ p+(q:ℤ)^2*c₂ p+(q:ℤ)^3*c₃ p:=coeff _ _ _ _ _
    have w:=Int.natCast_nonneg q
    linarith only [e,a,mul_nonneg w c,mul_nonneg (sq_nonneg (q:ℤ)) d,
      mul_nonneg (pow_nonneg w 3) f]
  rw [eqT,eqL,eqR,j];push_cast
  exact hh

#print axioms check30
#print axioms check_all
end Reentry.Exchange

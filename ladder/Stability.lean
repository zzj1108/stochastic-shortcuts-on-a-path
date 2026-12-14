import Model
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Ladder
open Finset

def near (e x y : ℤ) := x≤y+e ∧ y≤x+e
def matched (e : ℤ) (a b : Edge) := near e a.1 b.1 ∧ near e a.2 b.2
def close (e : ℤ) (u v : Layout) :=
  matched e u.f v.f ∧ matched e u.g v.g ∧ matched e u.h v.h

variable {e m n i j : ℤ} {s r : Net} {a b : Edge} {u v : Layout}
def stable (e h : ℤ) (s r : Net) := ∀ i j x y : ℤ, near e i x → near e j y →
    dist s i j ≤ dist r x y + h

theorem blank (e : ℤ) : stable e (2*e) [] [] := by
  intro i j x y p q;unfold near at p q;rw [dist,dist];omega
theorem step {h : ℤ} (k : 0≤h) (f : matched e a b) (g : stable e h s r) :
    stable e (2*h) (a::s) (b::r) := by
  obtain ⟨a,c⟩ := a;obtain ⟨b,d⟩ := b
  intro i j x y p q
  have t := g i j x y p q
  have l := g i a x b p f.1
  have m := g c j d y f.2 q
  have u := g i c x d p f.2
  have v := g a j b y f.1 q
  rw [dist,dist];omega

theorem each (d : 0≤e) (f : 0≤m) (h : ∀ i j, dist s i j≤dist r i j+e) :
    cost m s≤cost m r+e*m^2 := by
  have q (i : ℤ) (p : i∈Ico 0 m) :
      (∑ j∈Ico i m,dist s i j) ≤ (∑ j∈Ico i m,dist r i j)+m*e := by
    obtain ⟨a,b⟩ := mem_Ico.mp p
    have k := sum_le_sum (s:=Ico i m) (fun j _=>h i j)
    rw [sum_add_distrib,sum_const,Int.card_Ico,nsmul_eq_mul,Int.toNat_of_nonneg (by omega)] at k
    exact k.trans (by gcongr;omega)
  have l := sum_le_sum q
  rw [sum_add_distrib,sum_const,Int.card_Ico,sub_zero,nsmul_eq_mul,Int.toNat_of_nonneg f] at l
  unfold cost;linarith only [l]

theorem estimate {h : ℤ} (d : 0≤e) (f : 0≤m) (a : stable e h s r) (l : h≤16*e) :
    cost m s≤cost m r+16*e*m^2 := by
  apply each (by omega) f
  intro i j
  have z := a i j i j (by unfold near;omega) (by unfold near;omega)
  omega

theorem compare (d : 0≤e) (f : 0≤m) (h : close e u v) :
    single m u ≤ single m v +3*(16*e*m^2) ∧
    double m u ≤ double m v +3*(16*e*m^2) ∧
    triple m u ≤ triple m v +16*e*m^2 := by
  obtain ⟨a,b,c⟩ := h
  have s := step (by omega : 0≤2*e) a (blank e)
  have t := step (by omega : 0≤2*e) b (blank e)
  have w := step (by omega : 0≤2*e) c (blank e)
  have q := step (by omega) a t
  have r := step (by omega) a w
  have p := step (by omega) b w
  have z := step (by omega) a p
  unfold single double triple
  exact ⟨by linarith only [estimate d f s (by omega),estimate d f t (by omega),estimate d f w (by omega)],
    by linarith only [estimate d f q (by omega),estimate d f r (by omega),estimate d f p (by omega)],
    estimate d f z (by omega)⟩

theorem direct (s : Net) (i j : ℤ) : dist s i j≤max (i-j) (j-i) := by
  induction s with
  | nil => rw [dist]
  | cons z s ih =>
    obtain ⟨a,b⟩ := z
    rw [dist];exact (min_le_left _ _).trans ih

theorem extra (s : Net) (hm : 0≤m) :
    cost (m+1) s=cost m s+∑ i∈Ico 0 m, dist s i m := by
  have one : Ico m (m+1)={m} := by ext;simp;omega
  have self : dist s m m=0 := by have := nonneg s m m;have := direct s m m;omega
  unfold cost;rw [split_sum _ hm (by omega : m≤m+1),one,sum_singleton,one,sum_singleton,self,add_zero,
    ← sum_add_distrib]
  apply sum_congr rfl;intro i hi
  rw [split_sum _ (mem_Ico.mp hi).2.le (by omega : m≤m+1),one,sum_singleton]

theorem extended (s : Net) (hm : 0≤m) (h : m≤n) :
    cost m s ≤ cost n s ∧ cost n s ≤ cost m s+(n-m)*n^2 := by
  have H (k : ℤ) (l : m≤k) : k≤n →
      cost m s≤cost k s ∧ cost k s≤cost m s+(k-m)*n^2 := by
    revert l
    apply Int.le_induction (P:=fun z=>z≤n → cost m s≤cost z s ∧ cost z s≤cost m s+(z-m)*n^2)
    · simp
    · intro k hk ih
      intro hn
      have z := ih (by omega)
      have u := sum_nonneg (s:=Ico 0 k) (fun i _=>nonneg s i k)
      have w := sum_le_sum (s:=Ico 0 k) (g:=fun _=>n) (f:=fun i=>dist s i k) (by
        intro i hi;change dist s i k ≤ n;obtain ⟨p,q⟩ := mem_Ico.mp hi;have := direct s i k;omega)
      rw [sum_const,Int.card_Ico,sub_zero,nsmul_eq_mul,Int.toNat_of_nonneg (by omega)] at w
      rw [extra s (by omega : 0≤k)]
      have g := mul_le_mul_of_nonneg_right (show k≤n by omega) (show 0≤n by omega)
      exact ⟨by linarith only [z.1,u],by linarith only [z.2,w,g]⟩
  exact H n h le_rfl
#print axioms compare
#print axioms extended
end Ladder

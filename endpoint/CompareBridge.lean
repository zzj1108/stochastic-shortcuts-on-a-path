import LawOffsets
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PathLaw
def lam := 2*(3*R-4)
def proxy (p : ℤ) (z : Key) (t x : ℝ) := U p z t-lam*x*G z

theorem discrete_gain {r : Branch} (hr : r∈table) {z : Key} (hz : ok z)
    (h : 0<extra r z) : 1/10≤extra r z := by
  let j := z.b+max 0 (min z.a z.b-2)
  have jp : 0≤j := by have b := hz.2.1;unfold j;omega
  have zp := hz.1
  have eq : G z=(z.a:ℝ)+R*j := by unfold j G;push_cast;rfl
  have base : G r.init=1+R ∨ G r.init=2*R ∨ G r.init=2 := by
    have h₀ : r.init=qe ∨ r.init=ee ∨ r.init=qr := by
      simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rcases h₀ with e|e|e
    · left;rw [e];norm_num [G,qe]
    · right;left;rw [e];norm_num [G,ee];ring
    · right;right;rw [e];norm_num [G,qr]
  have lo := rb.1
  have hi : R<29/20 := by nlinarith [rsq]
  have sep : G z≤2 ∨ G z=1+R ∨ G z=2*R ∨ 3≤G z := by
    rw [eq]
    have ap : 0≤(z.a:ℝ) := by exact_mod_cast zp
    have rc : 0<R := by linarith
    have w : j=0 ∨ j=1 ∨ j=2 ∨ 3≤j := by omega
    rcases w with w|w|w|w
    · have m : z.a≤2 ∨ 3≤z.a := by omega
      rw [w,Int.cast_zero,mul_zero,add_zero]
      rcases m with m|m
      · left;exact_mod_cast m
      · right;right;right;exact_mod_cast m
    · rw [w,Int.cast_one,mul_one]
      have m : z.a=0 ∨ z.a=1 ∨ 2≤z.a := by omega
      rcases m with m|m|m
      · left;rw [m,Int.cast_zero];linarith
      · right;left;rw [m,Int.cast_one]
      · right;right;right;linarith [show (2:ℝ)≤z.a by exact_mod_cast m]
    · rw [w,Int.cast_ofNat]
      have m : z.a=0 ∨ 1≤z.a := by omega
      rcases m with m|m
      · right;right;left;rw [m,Int.cast_zero];ring
      · right;right;right;linarith [show (1:ℝ)≤z.a by exact_mod_cast m]
    · right;right;right
      linarith [mul_le_mul_of_nonneg_left (show (3:ℝ)≤j by exact_mod_cast w) rc.le]
  unfold extra at h ⊢
  rcases sep with a|a|a|a <;> rcases base with b|b|b <;> linarith only [a,b,h,lo,hi]

theorem compare_keys {r : Branch} {t x d e : ℝ} {i b : Key} (hr : r∈table)
    (hl : L r+e≤t) (hu : t<H r-e) (he : 0<e) (hx : 0≤x)
    (hd : 100*d<e) (hi : ok i) (hb : ok b)
    (ne : i=r.init → b≠r.init)
    (a : U r.parity i t≤U r.parity r.init t+2*d)
    (c : proxy r.parity b t x≤proxy r.parity i t x+2*d)
    (g : proxy r.parity i t x≤proxy r.parity r.rival t x+2*d) :
    i=r.init ∧ |x-F r t|<e := by
  have h := global hr (by linarith : L r≤t) (by linarith : t≤H r)
  have s : e≤slack r t := le_min (by linarith) (by linarith)
  have ii : i=r.init := by
    by_contra hh
    have q := s.trans ((h i hi).2.2 hh)
    unfold loss at q;linarith
  subst i
  have v := branch_valid hr (by linarith : L r≤t) (by linarith : t≤H r)
  have w : W r t=lam*F r t := by unfold W lam;ring
  have l : 2/5≤lam := by unfold lam;linarith [rb.1]
  unfold proxy at c g
  refine ⟨rfl,abs_lt.mpr ⟨?_,?_⟩⟩
  · by_contra! small
    have h1 := s.trans ((h b hb).2.2 (ne rfl))
    have h2 := (h b hb).1
    unfold diff at h2
    rw [w] at h2
    have h3 : loss r b t-lam*x*extra r b ≤2*d := by
      unfold loss extra;linarith only [c]
    have pos : 0<extra r b := by
      by_contra! bad
      have q := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith : 0≤lam) hx) bad
      linarith only [q,h3,h1,hd,he]
    have gap : 1/25≤lam*extra r b := by nlinarith [discrete_gain hr hb pos]
    have y := mul_le_mul gap (show e≤F r t-x by linarith) he.le (by linarith)
    linarith only [h2,h3,y,hd,he]
  · by_contra! large
    have h1 := v.meet
    unfold diff at h1;rw [w] at h1
    have h2 : loss r r.rival t-lam*x*extra r r.rival≥ -2*d := by
      unfold loss extra;linarith only [g]
    have q : 1/10 ≤ lam*extra r r.rival := by nlinarith [v.higher]
    have a1 := mul_le_mul q large he.le (by linarith)
    linarith only [h1,h2,a1,hd,he]
#print axioms compare_keys
end PathLaw

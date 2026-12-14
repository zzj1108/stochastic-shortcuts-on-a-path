import Bands
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

def bound : ℕ := cutoff + ⌈10000*errS height⌉₊ +
  ⌈100000000*(1+Cjoint+(3*(radius:ℝ)+16000))⌉₊

theorem bounds :
    (100000000:ℝ)≤bound ∧ 100000000*Cjoint≤(bound:ℝ) ∧
    100000000*(3*(radius:ℝ)+16000)≤(bound:ℝ) := by
  have e := Nat.le_ceil (100000000*(1+Cjoint+(3*(radius:ℝ)+16000)))
  have x := nonneg_constants.2.1
  unfold bound;push_cast
  have r := Nat.cast_nonneg (α:=ℝ) radius
  have l := Nat.cast_nonneg (α:=ℝ) cutoff
  have t := Nat.cast_nonneg (α:=ℝ) ⌈10000*errS height⌉₊
  refine ⟨?_,?_,?_⟩ <;> linarith only [e,x,r,l,t]

theorem boundNat : 100000000≤bound := by exact_mod_cast bounds.1

theorem ready (hn : bound≤n) : cutoff≤n ∧ large n ∧ 1≤(n:ℝ) ∧ Threshold n (probability n) := by
  have c : cutoff≤n := by unfold bound at hn;omega
  have b : ⌈10000*errS height⌉₊≤n := by unfold bound at hn;omega
  exact ⟨c,(Nat.le_ceil _).trans (by exact_mod_cast b),
    by exact_mod_cast (show 1≤n by have := boundNat;omega),
    correct n (by unfold cutoff at c;omega)⟩

theorem isTiny (hn : 1≤(n:ℝ)) {p : ℝ} (pp : 0≤p) (sm : (bound:ℝ)*((n:ℝ)^2*p)≤100*n) :
    tiny n p := by
  have nn : (0:ℝ)<n := by linarith
  have m := (mul_le_mul_iff_of_pos_left nn).mp
    (show (n:ℝ)*((n:ℝ)*p*bound)≤n*100 by linarith only [sm])
  have z : 0≤(n:ℝ)*p := by positivity
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left bounds.1 z,m,mul_le_mul_of_nonneg_right hn pp]
  · linarith only [mul_le_mul_of_nonneg_left bounds.2.1 z,m]
  · linarith only [mul_le_mul_of_nonneg_left bounds.2.2 z,m]

theorem anyFrame (hn : cutoff≤n) : ∃ t, Nonempty (Frame n t) := by
  have u : ∃ o i, n=size o i := by
    by_cases q : n%2=0
    · exact ⟨false,n/2,by simp [size];omega⟩
    · exact ⟨true,n/2,by simp [size];omega⟩
  obtain ⟨o,i,rfl⟩ := u
  exact ⟨_,makeFrame o i hn⟩

theorem forward (hn : bound≤n) (sm : (bound:ℝ)*W n≤n) :
    ∃ h j z w, Hit n h j z w ∧ (h:ℝ)≤4*W n ∧ probability n * V j h z w=8*h := by
  obtain ⟨cut,bg,nn,hp⟩ := ready hn
  obtain ⟨t,⟨g⟩⟩ := anyFrame cut
  obtain ⟨j,z,w,fz,az,aw⟩ := fit_exists g
  obtain ⟨a,b,ra,rb,lo,hi⟩ := represented fz
  have pp := (real_transition hp).1
  have tiny' := isTiny nn pp.le (show (bound:ℝ)*W n≤100*n by linarith)
  obtain ⟨lt,eq,_⟩ := g.exchange ra rb hp bg tiny'
  let h := a.solo-b.solo
  have sub : (h:ℤ)=(a.solo:ℤ)-b.solo := Int.natCast_sub lt.le
  have no := (Row.loss_eq j z w h).mp (by rw [sub];exact lo)
  have lh : (h:ℝ)=(a.solo:ℝ)-b.solo := by exact_mod_cast sub
  have gh : (j.joint8 z w:ℝ)=8*((b.joint:ℝ)-a.joint) := by exact_mod_cast hi
  have ee : probability n * V j h z w=8*h := by
    unfold V;rw [gh,lh];unfold line at eq;linarith only [eq]
  refine ⟨h,j,z,w,⟨by dsimp [h];omega,az,aw.le,fz.size,no⟩,?_,ee⟩
  unfold W
  have e := mul_le_mul_of_nonneg_left (broad az aw fz.size) pp.le
  unfold V at ee
  linarith only [ee,e,mul_le_mul_of_nonneg_right tiny'.1 (Nat.cast_nonneg (α:=ℝ) h),
    Nat.cast_nonneg (α:=ℝ) h]

theorem backward (a : Hit n h j z w) (sm : bound*h≤n) :
    probability n * V j h z w=8*h := by
  have hn := (Nat.le_mul_of_pos_right bound a.pos).trans sm
  obtain ⟨cut,bg,nn,hp⟩ := ready hn
  have small := (Nat.mul_le_mul_right h (show 100000≤bound by have := boundNat;omega)).trans sm
  obtain ⟨t,g,hf,ph⟩ := a.invert small cut
  obtain ⟨u,v,ru,rv,lo,hi⟩ := represented hf
  have h₀ := a.pos
  have h₁ : 0<(h:ℝ) := by exact_mod_cast h₀
  have h₂ := (j.loss_eq z w h).mpr a.norm
  have sub : (h:ℤ)=(u.solo:ℤ)-v.solo := by omega
  have lt : v.solo<u.solo := by omega
  have lh : (h:ℝ)=(u.solo:ℝ)-v.solo := by exact_mod_cast sub
  have gh : (j.joint8 z w:ℝ)=8*((v.joint:ℝ)-u.joint) := by exact_mod_cast hi
  have bot := (v_bounds a small).1
  have nn' : 0<(n:ℝ) := by linarith
  have pos : 0<V j h z w := lt_of_lt_of_le (by positivity) bot
  let r := 8*h/V j h z w
  have ep : r*V j h z w=8*h := div_mul_cancel₀ _ pos.ne'
  have rp : 0≤r := by unfold r;positivity
  have cap : (bound:ℝ)*h≤n := by exact_mod_cast sm
  have tr := isTiny nn rp (by
    have u' := mul_le_mul_of_nonneg_left bot rp
    have y : (n:ℝ)^2*r≤80*h := by linarith only [u',ep]
    linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) bound),cap,nn])
  have l (x : ℝ) : 8*(line v x-line u x)=x*V j h z w-8*h := by
    unfold V line;rw [gh,lh];ring
  have rr : probability n=r := g.reverseExchange ru rv hp bg ph tr lt
    (by linarith only [ep,l r]) (by
      intro x hx; linarith only [ep,l x,mul_lt_mul_of_pos_right hx pos])
  rw [rr];exact ep
#print axioms forward
#print axioms backward
end Ends

import CountBridge
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}
open EndPell Finset Real
open scoped Classical
variable {J : ℕ} {b : Ticket} {L X Y : ℝ}


theorem upperCount (P : ℕ → Prop) (x : 0≤X) : ((sel 0 X P).card:ℝ)≤X := by
  have e : sel X X P=∅ := by ext i;rw [mem_sel];simp;intros;linarith
  have r := (prefix_error (X:=X) P x).2
  simpa only [e,card_empty,Nat.cast_zero,sub_zero] using r

theorem Tpos (h : 0<J) : 1≤T J := by unfold T;linarith [(floor_bound h).1]

theorem estimate {c : ℝ} {S : Finset Ticket} (hj : 0<J) (d : S⊆cat J)
    (hl : T J≤L) (hx : L≤X)
    (e : sel L X (visitsAt c)=packets S L X) :
    |totalCount c X*rate-S.card*(log X-log L)|≤L*rate+S.card*(2*log 16) := by
  have u := packet_count d hj (by unfold T at hl;linarith [(floor_bound hj).1]) hx
  rw [←e,abs_le] at u
  have p := prefix_error (X:=X) (visitsAt c) (show 0≤L by linarith [Tpos hj])
  have q := mul_le_mul_of_nonneg_right p.2 rate_pos.le
  have v := mul_nonneg p.1 rate_pos.le
  unfold totalCount
  rw [abs_le];constructor <;> linarith only [u,q,v]

def slope (c : ℝ) : ℝ := (chosen ⌈c/K⌉₊ c).card

private theorem middle {c : ℝ} (hj : 0<J) (lower : K*J-K<c) (upper : c<K*J) :
    ∃ L : ℝ, T J≤L ∧ ∀ X, sel L X (visitsAt c)=packets (chosen J c) L X := by
  let δ := min (c-(K*J-K)) (K*J-c)
  have p : 0<δ := lt_min (by linarith) (by linarith)
  let L := max (T J) (600*J/δ)
  have l : T J≤L := le_max_left ..
  refine ⟨L,l,fun X => ?_⟩
  ext n
  rw [mem_sel,in_packets]
  have key {b : Ticket} (a : L<(n:ℝ)) (v : b∈cat J) {k : ℕ} (e : b.sz k=n) :
      visitsAt c n ↔ b∈chosen J c := by
    have g := l.trans_lt a
    have m := cert hj g v e
    have u : (b.h:ℝ)≤J := by exact_mod_cast (mem_cat.mp v).cap
    have x : |W n-K*b.h|<δ := by
      apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) n)
      have t := (div_lt_iff₀ p).mp ((le_max_right (T J) (600*J/δ)).trans_lt a)
      linarith only [t,m.err.1,u]
    have r := abs_lt.mp x
    have y : δ≤c-(K*J-K) := min_le_left ..
    have z : δ≤K*J-c := min_le_right ..
    rw [realVisit (above hj g).1,chosen,mem_filter,and_iff_right v]
    rcases (mem_cat.mp v).cap.eq_or_lt with w|w
    · rw [w] at r ⊢
      exact iff_of_false (by linarith) (by rintro (k|⟨k,_⟩) <;> linarith)
    · have v' : (b.h:ℝ)+1≤J := by exact_mod_cast w
      have h := mul_le_mul_of_nonneg_left v' (show 0≤K by linarith [scale.1])
      exact iff_of_true (by linarith) (Or.inl (by linarith))
  constructor
  · rintro ⟨a,x,m⟩
    have g := l.trans_lt a
    have y := (realVisit (above hj g).1).mp m
    obtain ⟨b,v,k,e⟩ := project hj g (by linarith)
    exact ⟨a,x,b,(key a v e).mp m,k,e⟩
  · rintro ⟨a,x,b,v,k,e⟩
    exact ⟨a,x,(key a (mem_filter.mp v).1 e).mpr v⟩

theorem fixed {c : ℝ} (hc : 0<c) :
    ∃ B : ℝ, ∀ X : ℝ, 1≤X →
      |totalCount c X*rate-slope c*log X|≤B := by
  let J := ⌈c/K⌉₊
  have kp : 0<K := by linarith [scale.1]
  have j : 0<J := Nat.ceil_pos.mpr (div_pos hc kp)
  have up : c≤K*J := by
    have r : c/K≤J := Nat.le_ceil _
    linarith only [(div_le_iff₀ kp).mp r]
  have low : K*J-K<c := by
    have r : (J:ℝ)<c/K+1 := Nat.ceil_lt_add_one (div_nonneg hc.le kp.le)
    linarith only [(lt_div_iff₀ kp).mp (show (J:ℝ)-1<c/K by linarith only [r])]
  have ex : ∃ L : ℝ, T J≤L ∧ ∀ X, sel L X (visitsAt c)=packets (chosen J c) L X := by
    rcases up.eq_or_lt with w|w
    · rw [w];exact ⟨_,le_rfl,fun _ => peak j le_rfl⟩
    · exact middle j low w
  obtain ⟨L,l,u⟩ := ex
  have lp := (Tpos j).trans l
  let S := chosen J c
  have d : S⊆cat J := filter_subset _ _
  have sl : slope c=S.card := rfl
  refine ⟨L*rate+S.card*(2*log 16)+S.card*log L,fun X x => ?_⟩
  rw [sl,abs_le]
  have b : 0≤(S.card:ℝ)*log L := mul_nonneg (by positivity) (log_nonneg lp)
  rcases le_total L X with g|g
  · have y := abs_le.mp (estimate j d l g (u X)); constructor <;> linarith only [b,y]
  · have m := mul_le_mul_of_nonneg_left (log_le_log (by linarith : 0<X) g)
      (Nat.cast_nonneg (α:=ℝ) S.card)
    have q := mul_le_mul_of_nonneg_right ((upperCount (visitsAt c) (by linarith : 0≤X)).trans g) rate_pos.le
    have p : 0≤totalCount c X*rate := mul_nonneg (by unfold totalCount;positivity) rate_pos.le
    have h : 0≤(S.card:ℝ)*(2*log 16) := mul_nonneg (by positivity) (mul_nonneg (by norm_num) (log_nonneg (by norm_num)))
    have w : 0≤(S.card:ℝ)*log X := mul_nonneg (by positivity) (log_nonneg x)
    change totalCount c X*rate≤_ at q
    constructor <;> linarith only [m,q,p,h,w]

def factor : ℝ := 100*bound
def constant := factor*rate+1000*(2*log 16+log factor)
theorem uniform (hj : 0<J) (x : (J:ℝ)≤X) :
    |totalCount (K*J) X*rate-(chosen J (K*J)).card*log (X/J)|≤constant*J := by
  have jp : 1≤(J:ℝ) := by exact_mod_cast hj
  have fp : 1≤factor := by unfold factor;linarith [bounds.1]
  have pj : 0<(J:ℝ) := by linarith
  have t : T J=factor*J := by unfold T factor floorSize;ring
  have eq : log (T J)=log factor+log J := by
    rw [t,Real.log_mul (by linarith) pj.ne']
  let S := chosen J (K*J)
  have d : S⊆cat J := filter_subset _ _
  have u : (S.card:ℝ)≤1000*J := by exact_mod_cast (card_le_card d).trans (cat_bound hj)
  have p := log_nonneg fp
  have y : 0≤2*log 16 := mul_nonneg (by norm_num) (log_nonneg (by norm_num))
  have a := mul_le_mul_of_nonneg_right u y
  have b := mul_le_mul_of_nonneg_right u p
  have h : 0≤(S.card:ℝ)*log factor := by positivity
  rw [Real.log_div (by linarith) pj.ne',abs_le]
  unfold constant
  change -_ ≤ _ - (S.card:ℝ)*_ ∧ _ - (S.card:ℝ)*_ ≤ _
  rcases le_total (T J) X with g|g
  · have q := abs_le.mp (estimate hj d le_rfl g (peak hj le_rfl))
    rw [eq,t] at q
    constructor <;> linarith only [q,a,b,h]
  · have v := log_le_log (pj.trans_le x) g;rw [eq] at v
    have m := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) S.card)
    have l := mul_le_mul_of_nonneg_left (log_le_log pj x) (Nat.cast_nonneg (α:=ℝ) S.card)
    have q := mul_le_mul_of_nonneg_right ((upperCount (visitsAt (K*J)) (by linarith : 0≤X)).trans g) rate_pos.le
    rw [t] at q
    have w : 0≤totalCount (K*J) X*rate := mul_nonneg (by unfold totalCount;positivity) rate_pos.le
    have o : 0≤1000*(J:ℝ)*(2*log 16) := by positivity
    change totalCount (K*J) X*rate≤_ at q
    constructor <;> linarith only [q,w,o,m,l,b,h]

#print axioms fixed
#print axioms uniform
end Ends

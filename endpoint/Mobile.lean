import SwitchBands
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}
open EndPell Finset Real
open scoped Classical
variable {J : ℕ} {b : Ticket} {L X Y : ℝ}

def duration (X ε : ℝ) := max 0 (log X+log ε)

theorem truncated {S : Finset Ticket} (ss : S⊆cat J) (hj : 0<J)
    (l : T J≤L) (x : 1≤X) :
    |((packets S L X).card:ℝ)*rate-S.card*max 0 (log X-log L)|≤S.card*(2*log 16) := by
  have p := (Tpos hj).trans l
  rcases le_total L X with g|g
  · rw [max_eq_right (sub_nonneg.mpr (log_le_log (by linarith) g))]
    exact packet_count ss hj (by unfold T at l;linarith [(floor_bound hj).1]) g
  · have h : packets S L X=∅ := by
      ext i;rw [in_packets];simp;intros;linarith
    rw [h,card_empty,Nat.cast_zero,zero_mul,
      max_eq_left (sub_nonpos.mpr (log_le_log (by linarith) g)),mul_zero,sub_zero,abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (log_nonneg (by norm_num)))

theorem mobile (hj : 0<J) (d : Bool) :
    ∃ B : ℝ, ∀ X ε : ℝ, 1≤X → 0<ε → ε≤1 →
      |(totalCount (right J d ε) X-totalCount (left J d ε) X)*rate-
        (rim J d).card*duration X ε|≤B := by
  let S := rim J d
  have ss : S⊆cat J := filter_subset _ _
  refine ⟨T J*rate+S.card*(2*log 16+log (T J)+log 2),?_⟩
  intro X ε x ep e
  rw [delta_eq J d ep]
  let L := max (T J) (1/(2*ε))
  let U := T J/ε
  let P := extraVisit J d ε
  have t := Tpos hj
  have tp : 0<T J := by linarith
  have l : T J≤L := le_max_left ..
  have u : T J≤U := (le_div_iff₀ ep).mpr (mul_le_of_le_one_right tp.le e)
  have a := abs_le.mp (truncated ss hj l x)
  have b := abs_le.mp (truncated ss hj u x)
  have diff : max 0 (log X-log L)≤duration X ε+log 2 := by
    have q := log_le_log (by positivity : 0<1/(2*ε)) (le_max_right (T J) _)
    rw [log_div (by norm_num) (by positivity),log_one,log_mul (by norm_num) ep.ne'] at q
    unfold duration L
    apply max_le
    · exact add_nonneg (le_max_left ..) (log_nonneg (by norm_num))
    · linarith only [q,le_max_right (0:ℝ) (log X+log ε)]
  have rem : duration X ε≤max 0 (log X-log U)+log (T J) := by
    unfold duration U;rw [log_div tp.ne' ep.ne']
    apply max_le
    · exact add_nonneg (le_max_left ..) (log_nonneg t)
    · linarith only [le_max_right (0:ℝ) (log X-(log (T J)-log ε))]
  have pr := prefix_error (X:=X) P tp.le
  have lo : packets S U X⊆sel (T J) X P := fun _ v => inside hj d ep e v
  have hi : sel (T J) X P⊆packets S L X := fun _ v => outside hj d ep e v
  have lo' : ((packets S U X).card:ℝ)≤(sel (T J) X P).card := by exact_mod_cast card_le_card lo
  have hi' : ((sel (T J) X P).card:ℝ)≤(packets S L X).card := by exact_mod_cast card_le_card hi
  have sn := Nat.cast_nonneg (α:=ℝ) S.card
  have mr := mul_le_mul_of_nonneg_right (pr.2) rate_pos.le
  have ml := mul_nonneg pr.1 rate_pos.le
  change |((sel 0 X P).card:ℝ)*rate-S.card*duration X ε|≤_
  rw [abs_le]
  constructor
  · linarith only [b.1,mul_le_mul_of_nonneg_right lo' rate_pos.le,ml,
      mul_le_mul_of_nonneg_left rem sn,mul_nonneg sn (log_nonneg (show (1:ℝ)≤2 by norm_num)),
      mul_nonneg tp.le rate_pos.le]
  · linarith only [a.2,mul_le_mul_of_nonneg_right hi' rate_pos.le,mr,
      mul_le_mul_of_nonneg_left diff sn,mul_nonneg sn (log_nonneg t)]

theorem atLevel (hj : 0<J) :
    ∃ B : ℝ, ∀ X : ℝ, 1≤X →
      |totalCount (K*J) X*rate-(chosen J (K*J)).card*log X|≤B := by
  have kp : 0<K := by linarith [scale.1]
  have h := fixed (mul_pos kp (show (0:ℝ)<J by exact_mod_cast hj))
  unfold slope at h
  rwa [mul_div_cancel_left₀ _ kp.ne',Nat.ceil_natCast] at h

theorem moving (hj : 0<J) (d : Bool) :
    ∃ B : ℝ, ∀ X ε : ℝ, 1≤X → 0<ε → ε≤1 →
      |totalCount (if d then K*J-ε else K*J+ε) X*rate-
        ((chosen J (K*J)).card*log X+
        (if d then -1 else 1)*(rim J d).card*duration X ε)|≤B := by
  obtain ⟨u,hu⟩ := atLevel hj
  obtain ⟨v,hv⟩ := mobile hj d
  refine ⟨u+v,fun X ε x ep e => ?_⟩
  have a := abs_le.mp (hu X x)
  have b := abs_le.mp (hv X ε x ep e)
  rw [abs_le]
  cases d <;> simp only [left,right,Bool.false_eq_true,↓reduceIte] at b ⊢ <;>
    constructor <;> linarith only [a,b]
#print axioms moving
end Ends

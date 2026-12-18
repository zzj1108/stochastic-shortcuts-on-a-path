import Dom16
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LimitPath
noncomputable section
abbrev Points16 := ℝ × ℝ × ℝ × ℝ
def rectBox16 : Set Points16 :=
  band16 (174771/1000000) ×ˢ (band16 (281289/1000000) ×ˢ
    (band16 (681191/1000000) ×ˢ band16 (832689/1000000)))

theorem rect_mem16 (a b c d : ℝ) : (a,b,c,d)∈rectBox16 ↔ region16 a b c d := by
  change (a∈band16 _ ∧ b∈band16 _ ∧ c∈band16 _ ∧ d∈band16 _) ↔ _
  rw [inbox16,inbox16,inbox16,inbox16]
  rfl

theorem compact16 : IsCompact rectBox16 := by
  have c (z : ℝ) : IsCompact (band16 z):=isCompact_Icc
  exact (c (174771/1000000)).prod ((c (281289/1000000)).prod
    ((c (681191/1000000)).prod (c (832689/1000000))))

def enc16 (z : Points16) := braid z.1 z.2.1 z.2.2.1 z.2.2.2

theorem continuous16 : Continuous enc16 := by
  apply continuous_pi
  intro i
  have t : i=0 ∨ i=1 ∨ i=2:=by omega
  rcases t with rfl|rfl|rfl
  · exact continuous_fst.prodMk (continuous_snd.snd.fst)
  · exact continuous_fst.prodMk (continuous_snd.snd.snd)
  · exact continuous_snd.fst.prodMk (continuous_snd.snd.snd)

theorem minimize16 (f : Points16 → ℝ) (cf : Continuous f) :
    ∃ a b c d, region16 a b c d ∧ ∀ i j k l, region16 i j k l → f (a,b,c,d)≤f (i,j,k,l) := by
  have h : rectBox16.Nonempty:=⟨(ax16,bx16,cx16,dx16), (rect_mem16 _ _ _ _).mpr center16⟩
  obtain ⟨⟨a,b,c,d⟩,e,u⟩:=compact16.exists_isMinOn h cf.continuousOn
  refine ⟨a,b,c,d,(rect_mem16 a b c d).mp e,?_⟩
  intro i j k l g
  exact u ((rect_mem16 i j k l).mpr g)
end
end LimitPath

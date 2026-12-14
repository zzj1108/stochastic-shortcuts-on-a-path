import Inert
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Ends.Sieve
open Filter Topology Finset
open scoped Classical
variable {p n a b N : ℕ} {S : Finset ℕ}


private theorem tail (g : BddAbove {x | ∃ S, onlyBad S ∧ x=mass S})
    {ε : ℝ} (h : 0<ε) : ∃ P : Finset ℕ, onlyBad P ∧
    ∀ S, onlyBad S → Disjoint S P → mass S<ε := by
  let v := {x | ∃ S, onlyBad S ∧ x=mass S}
  have ne : v.Nonempty := ⟨_,∅,by simp [onlyBad],rfl⟩
  obtain ⟨_,⟨P,ok,rfl⟩,m⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup v) h)
  refine ⟨P,ok,fun S b d => ?_⟩
  have x : onlyBad (S ∪ P) := fun p a => (mem_union.mp a).elim (b p) (ok p)
  have o := le_csSup g (show mass (S ∪ P)∈v from ⟨_,x,rfl⟩)
  change mass (S ∪ P)≤sSup v at o
  rw [show mass (S ∪ P)=mass S+mass P from sum_union d] at o;linarith only [o,m]

private theorem progression (h : onlyBad S) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ (∀ p∈S,p∣b) ∧ ∀ i, ∃ p, bad p ∧ ¬p∣b ∧ p∣a+b*i := by
  let m := ∏ p ∈ S, p
  have odd : m%2=1 := odd_product h
  have y : m%8=1 ∨ m%8=3 ∨ m%8=5 ∨ m%8=7 := by omega
  have s : m^2%8=1 := by
    rw [sq,Nat.mul_mod];rcases y with u|u|u|u <;> rw [u]
  have mp : 0<m := by omega
  refine ⟨1+2*m^2,8*m,by omega,by omega,?_,?_⟩
  · exact fun p a => dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i) a) 8
  · intro i
    have g : (1+2*m^2+8*m*i)%8=3 := by rw [mul_assoc 8];omega
    obtain ⟨q,k,r⟩ := factor g
    refine ⟨q,k,fun l => ?_,r⟩
    have x := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left l i)).mpr r
    have nd : ¬q∣8 := by
      intro u
      have d := k.1.dvd_of_dvd_pow (show q∣2^3 from u)
      have o := Nat.le_of_dvd (by decide : 0<2) d
      have := k.2;omega
    have dm := (k.1.dvd_mul.mp l).resolve_left nd
    exact k.1.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
      (dvd_pow dm (by decide : 2≠0)) 2)).mpr x)

private theorem sum_bound {f : ℕ → Finset ℕ} {x : ℝ}
    (h : ∀ p∈S, ((f p).card:ℝ)≤x*weight p) : ((S.biUnion f).card:ℝ)≤x*mass S := by
  unfold mass;rw [mul_sum]
  have w : ((S.biUnion f).card:ℝ)≤((∑ p∈S, (f p).card : ℕ):ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=S) (t:=f))
  rw [Nat.cast_sum] at w
  exact w.trans (sum_le_sum h)

theorem unbounded : ¬ BddAbove {x | ∃ S, onlyBad S ∧ x=mass S} := by
  intro g
  obtain ⟨P,ok,U⟩ := tail g (by norm_num : (0:ℝ)<1/8)
  obtain ⟨a,b,ha,hb,hdiv,prog⟩ := progression ok
  let D := a+b
  have pd : 0<(D:ℝ) := by unfold D;positivity
  obtain ⟨Q,_,V⟩ := tail g (show (0:ℝ)<1/(4*D) by positivity)
  let N := Q.sup id + 1
  have hn : 0<N := Nat.succ_pos _
  let A := (range (N+1)).filter (fun p => bad p ∧ ¬p∣b)
  let B := (range (D*N+1)).filter (fun p => bad p ∧ N<p)
  have x : mass A<1/8 := by
    apply U _ (fun _ h => (mem_filter.mp h).2.1)
    exact disjoint_left.mpr (fun _ u v => (mem_filter.mp u).2.2 (hdiv _ v))
  have y : mass B<1/(4*D) := by
    apply V _ (fun _ h => (mem_filter.mp h).2.1)
    refine disjoint_left.mpr (fun p h l => ?_)
    have o : p≤Q.sup id := le_sup (f:=id) l
    have d := (mem_filter.mp h).2.2;unfold N at d;omega
  let f := slice a b N
  have cover : range N ⊆ (A.biUnion f) ∪ (B.biUnion f) := by
    intro i v
    obtain ⟨p,k,u,e⟩ := prog i
    have w : i∈f p := mem_filter.mpr ⟨v,e⟩
    apply mem_union.mpr
    rcases le_or_gt p N with z|z
    · exact Or.inl (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),k,u⟩,w⟩)
    · have c := Nat.le_of_dvd (by omega : 0<a+b*i) e
      have r := mem_range.mp v
      have t : p≤D*N := by unfold D;nlinarith
      exact Or.inr (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),k,z⟩,w⟩)
  have b₁ := sum_bound (f:=f) (S:=A) (x:=2*N) (by
    intro p h;obtain ⟨v,u,r⟩ := mem_filter.mp h
    exact filter_bound u.1 r (Nat.le_of_lt_succ (mem_range.mp v)))
  have b₂ := sum_bound (f:=f) (S:=B) (x:=(D:ℝ)*N)
    (fun p h => large_bound (mem_filter.mp h).2.1.1 ha hb hn)
  have t := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at t
  have r : (N:ℝ)≤(A.biUnion f).card+((B.biUnion f).card:ℝ) := by exact_mod_cast t
  have pn : 0<(N:ℝ) := by exact_mod_cast hn
  linarith only [r,b₁,b₂,mul_lt_mul_of_pos_left x pn,
    mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mp y) pn,pn]

theorem far (C : ℝ) (M : ℕ) : ∃ S, onlyBad S ∧ (∀ p∈S,M<p) ∧ C<mass S := by
  obtain ⟨S,x,h⟩ : ∃ S, onlyBad S ∧ C+mass (range (M+1))<mass S := by
    by_contra! o
    apply unbounded
    refine ⟨C+mass (range (M+1)),?_⟩
    rintro _ ⟨S,b,rfl⟩
    exact o S b
  let v := S \ range (M+1)
  refine ⟨v,fun p t => x p (mem_sdiff.mp t).1,fun p t => ?_,?_⟩
  · have e := (mem_sdiff.mp t).2;rw [mem_range] at e;omega
  · have e : S⊆v ∪ range (M+1) := by
      intro p t;by_cases z : p∈range (M+1)
      · exact mem_union_right _ z
      · exact mem_union_left _ (mem_sdiff.mpr ⟨t,z⟩)
    have y : Disjoint v (range (M+1)) := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp a).2 b)
    have w : mass S ≤ mass (v ∪ range (M+1)) := sum_le_sum_of_subset_of_nonneg e
      (by intros; unfold weight;positivity)
    unfold mass at w h ⊢
    rw [sum_union y] at w;linarith
#print axioms unbounded
end Ends.Sieve

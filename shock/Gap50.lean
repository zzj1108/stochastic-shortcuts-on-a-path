import Incidence50

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {x : V}
variable {F : Finset (V×V)} {e f : V×V}

omit [DecidableEq V] in
theorem Clean.meets_star (c : Clean G F)
    (p : e∈F) (a : touches e x) (b : ¬touches f x)
    (r : touches f e.1 ∨ touches f e.2) :
    ∃ y, touches e y ∧ touches f y ∧ y∈G.N x := by
  have step (y : V) (i : touches e y) (j : touches f y) :
      ∃ z, touches e z ∧ touches f z ∧ z∈G.N x :=
    ⟨y, i, j, c.adj p a i (fun eq => b (eq.symm ▸ j))⟩
  rcases r with u|u
  · exact step _ (.inl rfl) u
  · exact step _ (.inr rfl) u

variable [Fintype V] [Nonempty V]

theorem Clean.square_star (c : Clean G F) (h : Moore G k) :
    energy (live G F) k = F.card*(F.card+1) ↔ star F := by
  rw [(c.square h).2]
  constructor
  · intro cover
    rcases F.eq_empty_or_nonempty with E|⟨e,p⟩
    · exact ⟨Classical.arbitrary V,by simp [E]⟩
    by_cases a : ∀ f∈F,touches f e.1
    · exact ⟨e.1,a⟩
    push_neg at a
    obtain ⟨f,q,b⟩ := a
    have d := (cover e p f q).resolve_left b
    refine ⟨e.2,?_⟩
    intro g j
    by_contra u
    have v := (cover e p g j).resolve_right u
    obtain ⟨y,t,w,z⟩ := c.meets_star q d u (cover f q g j)
    have r : y ≠ e.1 := fun eq => b (eq ▸ t)
    exact h.triangle (c e p).1 (c.adj j v w r.symm) z
  · rintro ⟨x,p⟩ e a f b
    rcases p e a with eq|eq
    · exact .inl (eq.symm ▸ p f b)
    · exact .inr (eq.symm ▸ p f b)

#print axioms Clean.square_star

def apart (e f : V×V) : ℕ :=
  if touches f e.1 ∨ touches f e.2 then 0 else 1

omit [Fintype V] [Nonempty V] in
theorem apart_sym (e f : V×V) : apart e f = apart f e := by
  have j : touches f e.1 ∨ touches f e.2 ↔ touches e f.1 ∨ touches e f.2 := by
    unfold touches
    constructor <;> rintro ((a|a)|(a|a)) <;> first | exact .inl (.inl a.symm) | exact .inl (.inr a.symm) | exact .inr (.inl a.symm) | exact .inr (.inr a.symm)
  simp only [apart,j]

omit [DecidableEq V] [Fintype V] [Nonempty V] in
theorem Clean.same_edge (c : Clean G F) {y : V}
    (p : e∈F) (q : f∈F) (u : x≠y)
    (a : touches e x) (b : touches e y) (d : touches f x) (t : touches f y) :
    e=f := by
  have aux (j : V×V) (i : touches j x) (l : touches j y) : j=(x,y) ∨ j=(y,x) := by
    rcases i with g|g <;>rcases l with m|m
    · exact (u (g.symm.trans m)).elim
    · exact .inl (Prod.ext g m)
    · exact .inr (Prod.ext m g)
    · exact (u (g.symm.trans m)).elim
  have rev := (c e p).2
  rcases aux e a b with rfl|rfl <;>rcases aux f d t with rfl|rfl
  · rfl
  · exact (rev q).elim
  · exact (rev q).elim
  · rfl

omit [Fintype V] [Nonempty V] in
theorem Clean.star_cross (c : Clean G F) (h : Moore G k) (q : f∈F)
    (n : ¬touches f x) :
    (ends F x).card - 1 ≤ ∑ e∈ends F x,apart e f := by
  let P (e : V×V) := touches f e.1 ∨ touches f e.2
  have a : ((ends F x).filter P).card ≤ 1 := by
    rw [card_le_one]
    intro e i g j
    obtain ⟨u,v⟩ := mem_filter.mp i
    obtain ⟨r,s⟩ := mem_filter.mp j
    obtain ⟨p,t⟩ := mem_filter.mp u
    obtain ⟨l,w⟩ := mem_filter.mp r
    obtain ⟨y,ey,fy,ay⟩ := c.meets_star p t n v
    obtain ⟨z,gz,fz,az⟩ := c.meets_star l w n s
    have d : y=z := by
      by_contra b
      exact h.triangle (c.adj q fy fz b) (G.sym ay) (G.sym az)
    subst z
    exact c.same_edge p l (fun eq : x=y => n (eq.symm ▸ fy)) t ey w gz
  have b : (∑ e∈ends F x,apart e f) + ((ends F x).filter P).card = (ends F x).card := by
    have y : ((ends F x).filter P).card = ∑ e∈ends F x, if P e then (1:ℕ) else 0 := by simp
    rw [y,←sum_add_distrib]
    calc
      _ = ∑ _e∈ends F x,(1:ℕ) := by
        apply sum_congr rfl
        intro e _
        simp only [P,apart]
        split <;> decide
      _ = _ := by simp
  omega

omit [Nonempty V] in
theorem Clean.apart_count (c : Clean G F) (h : Moore G k) :
    energy (live G F) k + (∑ e∈F,∑ f∈F,apart e f) = F.card*(F.card+1) := by
  unfold energy
  simp_rw [c.incidence h,pow_two]
  rw [c.sum_ends (fun x=>(ends F x).card),←sum_add_distrib]
  have ind (x : V) : (ends F x).card = ∑ f∈F, if touches f x then (1:ℕ) else 0 := by
    simp [ends]
  calc
    _ = ∑ _e∈F,(F.card+1) := by
      apply sum_congr rfl
      intro e p
      rw [ind,ind,←sum_add_distrib,←sum_add_distrib]
      calc
        _ = ∑ f∈F,((1:ℕ) + if f=e then 1 else 0) := by
          apply sum_congr rfl
          intro f q
          by_cases a : f=e
          · subst f; simp [apart,touches]
          have b (i : touches f e.1) (j : touches f e.2) : False :=
            a (c.same_edge q p (c.distinct p) i j (.inl rfl) (.inr rfl))
          simp only [apart,if_neg a]
          by_cases i : touches f e.1
          · have j : ¬ touches f e.2 := b i
            simp [i,j]
          · by_cases j : touches f e.2 <;> simp [i,j]
        _ = _ := by simp [sum_add_distrib,p]
    _ = _ := by simp
#print axioms Clean.apart_count

omit [Nonempty V] in
theorem Clean.local_gap (c : Clean G F) (h : Moore G k) (x : V) :
    energy (live G F) k + 2*((ends F x).card-1)*(F.card-(ends F x).card) ≤
      F.card*(F.card+1) := by
  let A := ends F x
  let B := F.filter (fun f=>¬touches f x)
  have sa : A ⊆ F := filter_subset _ _
  have sb : B ⊆ F := filter_subset _ _
  have parts (w : V×V → ℕ) :
      ∑ e∈A,w e + ∑ e∈B,w e = ∑ e∈F,w e :=
    sum_filter_add_sum_filter_not F (fun e=>touches e x) w
  have size : A.card+B.card=F.card := by simpa using parts (fun _=>1)
  have cross : (A.card-1)*B.card ≤ ∑ f∈B,∑ e∈A,apart e f := by
    calc
      _ = ∑ _f∈B,(A.card-1) := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro f i
        exact c.star_cross h (mem_filter.mp i).1 (mem_filter.mp i).2
  have dual : (A.card-1)*B.card ≤ ∑ e∈A,∑ f∈B,apart e f := by
    rw [sum_comm]; exact cross
  have flip : (A.card-1)*B.card ≤ ∑ f∈B,∑ e∈A,apart f e := by
    apply cross.trans
    apply sum_le_sum
    intro f _
    apply sum_le_sum
    intro e _
    exact le_of_eq (apart_sym _ _)
  have upper := dual.trans (sum_le_sum (fun _ _=>sum_le_sum_of_subset sb))
  have lower := flip.trans (sum_le_sum (fun _ _=>sum_le_sum_of_subset sa))
  rw [←c.apart_count h,←parts (fun e=>∑ f∈F,apart e f)]
  change _ + 2*(A.card-1)*(F.card-A.card) ≤ _
  rw [mul_assoc,show F.card-A.card=B.card by omega,two_mul]
  exact Nat.add_le_add_left (Nat.add_le_add upper lower) _
#print axioms Clean.local_gap

omit [Nonempty V] in
theorem Clean.gap (c : Clean G F) (h : Moore G k) (s : ¬star F) :
    energy (live G F) k + 2*(F.card-2) ≤ F.card*(F.card+1) := by
  by_cases d : ∀ x, (ends F x).card ≤ 1
  · have r : spreadOut (live G F) k := by
      intro x
      rw [c.incidence h]
      exact d x
    rw [(moments _ _).2.2.1.mpr r,c.total h]
    rcases le_or_gt F.card 2 with m|m
    · rw [Nat.sub_eq_zero_of_le m, mul_zero,add_zero]
      rcases Nat.eq_zero_or_pos F.card with z|z
      · simp [z]
      · nlinarith
    · have z : F.card-2+2=F.card := by omega
      nlinarith
  push_neg at d
  obtain ⟨x,a⟩ := d
  have b : (ends F x).card < F.card := by
    apply lt_of_not_ge
    intro j
    have g : ends F x = F := eq_of_subset_of_card_le (filter_subset _ _) j
    exact s ⟨x,fun e p => (mem_filter.mp (show e∈ends F x by rw [g];exact p)).2⟩
  have r := c.local_gap h x
  have u : 1 ≤ (ends F x).card-1 := by omega
  have v : 1 ≤ F.card-(ends F x).card := by omega
  have w : (ends F x).card-1 + (F.card-(ends F x).card) = F.card-2+1 := by omega
  nlinarith only [r,w,u,v]

#print axioms Clean.gap
end Shortcuts.Horizon

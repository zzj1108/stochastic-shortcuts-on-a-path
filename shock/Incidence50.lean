import MatchingMain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {x y z : V}
variable {F : Finset (V×V)} {e f : V×V}
def Clean (G : Net V) (F : Finset (V×V)) :=
  ∀ e∈F,e.2∈G.N e.1 ∧ (e.2,e.1)∉F
def touches (e : V×V) (x : V) := e.1=x ∨ e.2=x
instance (e : V×V) (x : V) : Decidable (touches e x):=by unfold touches;infer_instance
def ends (F : Finset (V×V)) (x : V) := F.filter fun e=>touches e x
def star (F : Finset (V×V)) := ∃ x,∀ e∈F,touches e x
def across (x : V) (e : V×V) := if e.1=x then e.2 else e.1

omit [DecidableEq V] in
theorem Clean.distinct (c : Clean G F) (p : e∈F) : e.1≠e.2:=by
  intro v
  have t:=(c e p).1
  rw [v] at t
  exact G.loop _ t
theorem Clean.either (c : Clean G F) (p : e∈F) (g : touches e x) :
    e=(x,across x e) ∨ e=(across x e,x):=by
  rcases g with t|t
  · left; exact Prod.ext t (by simp [across,t])
  · right;exact Prod.ext (by simp [across,show e.1≠x from (c.distinct p).trans_eq t]) t

omit [DecidableEq V] in
theorem Clean.adj (c : Clean G F) (p : e∈F) (a : touches e x) (b : touches e y)
    (d : x≠y) : y∈G.N x:=by
  rcases a with rfl|rfl <;>rcases b with rfl|rfl
  · exact (d rfl).elim
  · exact (c e p).1
  · exact G.sym (c e p).1
  · exact (d rfl).elim

theorem Clean.incidence (c : Clean G F) (h : Moore G k) (x : V) :
    deficit (live G F) k x=(ends F x).card:=by
  have t : ((G.N x) \ (live G F).N x).card=deficit (live G F) k x:=by
    rw [card_sdiff (live_sub G F x),h.deg];rfl
  rw [←t,eq_comm]
  apply card_bij (fun e _=>across x e)
  · intro e i
    obtain ⟨p,q⟩:=mem_filter.mp i
    rw [mem_sdiff,live_iff]
    have z:=(c e p).1
    rcases c.either p q with v|v
    · rw [v] at z
      exact ⟨z,fun s=>s.2.1 (v ▸ p)⟩
    · rw [v] at z
      exact ⟨G.sym z,fun s=>s.2.2 (v ▸ p)⟩
  · intro e i f j g
    obtain ⟨p,q⟩:=mem_filter.mp i
    obtain ⟨r,s⟩:=mem_filter.mp j
    have w:=(c e p).2
    change across x e=across x f at g
    rcases c.either p q with a|a <;>rcases c.either r s with b|b
    · exact a.trans ((congrArg (fun z=>(x,z)) g).trans b.symm)
    · rw [a] at w;rw [b,←g] at r;exact (w r).elim
    · rw [a] at w;rw [b,←g] at r;exact (w r).elim
    · exact a.trans ((congrArg (fun z=>(z,x)) g).trans b.symm)
  · intro y i
    rw [mem_sdiff,live_iff] at i
    have a : x≠y:=by rintro rfl;exact G.loop _ i.1
    by_cases t : (x,y)∈F
    · exact ⟨(x,y),mem_filter.mpr ⟨t,.inl rfl⟩,by simp [across]⟩
    have z : (y,x)∈F:=Classical.byContradiction (fun r=>i.2 ⟨i.1,t,r⟩)
    exact ⟨(y,x),mem_filter.mpr ⟨z,.inr rfl⟩,by simp [across,a.symm]⟩

theorem Clean.pair (c : Clean G F) (p : e∈F) :
    (ends F e.1).card+(ends F e.2).card≤F.card+1 ∧
    ((ends F e.1).card+(ends F e.2).card=F.card+1 ↔ ∀ f∈F,touches f e.1 ∨ touches f e.2):=by
  have a : (ends F e.1 ∩ ends F e.2)={e}:=by
    ext f
    simp only [ends,mem_inter,mem_filter,mem_singleton]
    constructor
    · rintro ⟨⟨q,u⟩,_,v⟩
      have n:=c.distinct p
      rcases u with i|i <;>rcases v with j|j
      · exact (n (i.symm.trans j)).elim
      · exact Prod.ext i j
      · have r : f=(e.2,e.1):=Prod.ext j i
        exact ((c e p).2 (r ▸ q)).elim
      · exact (n (i.symm.trans j)).elim
    · rintro rfl;exact ⟨⟨p,.inl rfl⟩,p,.inr rfl⟩
  have b : ends F e.1 ∪ ends F e.2 ⊆ F:=union_subset (filter_subset _ _) (filter_subset _ _)
  have t:=card_union_add_card_inter (ends F e.1) (ends F e.2)
  rw [a,card_singleton] at t
  rw [←t]
  refine ⟨Nat.add_le_add_right (card_le_card b) 1,?_⟩
  constructor
  · intro g f q
    have u:=eq_of_subset_of_card_le b (by omega)
    have v : f∈ends F e.1 ∪ ends F e.2:=u.symm ▸ q
    simpa [ends,q] using v
  · intro g
    have u : F ⊆ ends F e.1 ∪ ends F e.2:=by
      intro f p
      simpa [ends,p] using g f p
    rw [Subset.antisymm b u]

variable [Fintype V]
theorem Clean.sum_ends (c : Clean G F) (w : V→ℕ) :
    ∑ x, (ends F x).card*w x=∑ e∈F,(w e.1+w e.2):=by
  have a (x : V) : (ends F x).card*w x=∑ e∈F,if touches e x then w x else 0:=by
    rw [←sum_filter];simp [ends]
  simp_rw [a]
  rw [sum_comm]
  apply sum_congr rfl
  intro e p
  have j : univ.filter (touches e)={e.1,e.2}:=by
    ext x
    simp [touches,eq_comm]
  rw [←sum_filter,j,sum_insert (by simpa using c.distinct p),sum_singleton]

theorem Clean.total (c : Clean G F) (h : Moore G k) :
    mass (live G F) k=2*F.card:=by
  unfold mass
  simp_rw [c.incidence h]
  simpa [mul_comm] using c.sum_ends (fun _=>1)

theorem Clean.square (c : Clean G F) (h : Moore G k) :
    energy (live G F) k≤F.card*(F.card+1) ∧
    (energy (live G F) k=F.card*(F.card+1) ↔
      ∀ e∈F,∀ f∈F,touches f e.1 ∨ touches f e.2):=by
  unfold energy
  simp_rw [c.incidence h,pow_two]
  rw [c.sum_ends (fun x=>(ends F x).card)]
  have f : F.card*(F.card+1)=∑ _e∈F,(F.card+1):=by simp
  rw [f]
  have l (e : V×V) (p : e∈F):=(c.pair p).1
  refine ⟨sum_le_sum l,?_⟩
  rw [sum_eq_sum_iff_of_le l]
  exact forall_congr' fun e=>forall_congr' fun p=>(c.pair p).2
#print axioms Clean.incidence
#print axioms Clean.total
#print axioms Clean.square
end Shortcuts.Horizon

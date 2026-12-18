import FaultMain

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcuts.Horizon.Embedded
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k r : ℕ} {S T : Finset V}
variable {x y a b : V}

def degIn (G : Net V) (S : Finset V) (x : V) := (G.N x ∩ S).card

/-- The order and the induced degree suffice in a Moore host. -/
structure Core (G : Net V) (S : Finset V) (r : ℕ) : Prop where
  size : S.card = r^2 + 1
  reg : ∀ x ∈ S, degIn G S x = r

theorem edge_count (G : Net V) (S T : Finset V) :
    ∑ x ∈ S, degIn G T x = ∑ y ∈ T, degIn G S y := by
  have f (x : V) (R : Finset V) :
      degIn G R x = ∑ y ∈ R, if y ∈ G.N x then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id,degIn,inter_comm]
    congr 1
  simp_rw [f]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [show (i ∈ G.N j ↔ j ∈ G.N i) from ⟨fun t=>G.sym t,fun t=>G.sym t⟩]

def internal (G : Net V) (S : Finset V) (x y : V) :=
  (if y ∈ G.N x then 1 else 0) + degIn G (G.N x ∩ S) y

theorem restricted_row (G : Net V) (S : Finset V) (x : V) :
    ∑ y ∈ S, internal G S x y = degIn G S x + ∑ a ∈ G.N x ∩ S, degIn G S a := by
  unfold internal
  rw [sum_add_distrib,edge_count,sum_boole,Nat.cast_id]
  congr 1
  unfold degIn
  rw [inter_comm]
  congr 1

theorem Core.complete (h : Moore G k) (q : Core G S r) (p : x ∈ S)
    (u : y ∈ S) (n : y ≠ x) : internal G S x y = 1 := by
  have le (z : V) (i : z ∈ S.erase x) : internal G S x z ≤ 1 := by
    rw [←h.unique x z (mem_erase.mp i).1.symm,internal,routes,degIn]
    apply Nat.add_le_add_left
    rw [inter_comm (G.N x) (G.N z)]
    exact card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left)
  have row := restricted_row G S x
  have f : ∑ a ∈ G.N x ∩ S, degIn G S a = r^2 := by
    calc
      _ = ∑ _a ∈ G.N x ∩ S, r := sum_congr rfl fun a i => q.reg a (mem_inter.mp i).2
      _ = r^2 := by simp [show (G.N x ∩ S).card = r from q.reg x p,pow_two]
  have self : internal G S x x = r := by
    simp [internal,G.loop,degIn,←inter_assoc,show (G.N x ∩ S).card = r from q.reg x p]
  rw [←sum_erase_add _ _ p,self,f,q.reg x p] at row
  have all : ∑ z ∈ S.erase x, internal G S x z = ∑ _z ∈ S.erase x, (1:ℕ) := by
    simp [card_erase_of_mem p,q.size]; omega
  exact (sum_eq_sum_iff_of_le le).mp all y (mem_erase.mpr ⟨n,u⟩)

theorem Core.thin (h : Moore G k) (q : Core G S r) (n : x ∉ S) :
    degIn G S x ≤ 1 := by
  rw [degIn,card_le_one]
  intro a i b j
  obtain ⟨p,u⟩ := mem_inter.mp i
  obtain ⟨v,w⟩ := mem_inter.mp j
  by_contra d
  have f := q.complete h u w (Ne.symm d)
  rw [internal,if_neg (show b ∉ G.N a from fun e => h.triangle e (G.sym p) (G.sym v)),
    zero_add,degIn] at f
  obtain ⟨z,t⟩ := card_pos.mp (show 0 < (G.N b ∩ (G.N a ∩ S)).card by omega)
  obtain ⟨bz,az⟩ := mem_inter.mp t
  have eq := h.only d (G.sym p) (G.sym v) (mem_inter.mp az).1 bz
  exact n (eq.symm ▸ (mem_inter.mp az).2)

variable [Fintype V]

def near (G : Net V) (S : Finset V) := univ.filter fun x => x ∉ S ∧ degIn G S x = 1
def far (G : Net V) (S : Finset V) := univ.filter fun x => x ∉ S ∧ degIn G S x = 0

@[simp] theorem mem_near : x ∈ near G S ↔ x ∉ S ∧ degIn G S x = 1 := by simp [near]
@[simp] theorem mem_far : x ∈ far G S ↔ x ∉ S ∧ degIn G S x = 0 := by simp [far]

theorem Core.split (h : Moore G k) (q : Core G S r) (T : Finset V) :
    (T ∩ S).card + (T ∩ near G S).card + (T ∩ far G S).card = T.card := by
  have ind (U : Finset V) : (T ∩ U).card = ∑ x ∈ T, if x ∈ U then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]; congr 1
  rw [ind,ind,ind,←sum_add_distrib,←sum_add_distrib]
  calc
    _ = ∑ _x ∈ T, (1:ℕ) := by
      apply sum_congr rfl
      intro x _
      by_cases n : x ∈ S
      · simp [n]
      have t := q.thin h n
      rcases show degIn G S x = 0 ∨ degIn G S x = 1 by omega with u|u <;> simp [u,n]
    _ = T.card := by simp

theorem Core.incidence (h : Moore G k) (q : Core G S r) (T : Finset V) :
    ∑ x ∈ S, degIn G T x = (T ∩ S).card * r + (T ∩ near G S).card := by
  rw [edge_count]
  have f (U : Finset V) (m : ℕ) :
      (T ∩ U).card*m = ∑ x ∈ T, if x ∈ U then m else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul]
    congr 2
  rw [f,←mul_one (T ∩ near G S).card,f,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases n : x ∈ S
  · simp [n,q.reg x n]
  have t := q.thin h n
  rcases show degIn G S x = 0 ∨ degIn G S x = 1 by omega with u|u <;> simp [u,n]

theorem Core.layer_sum (h : Moore G k) (q : Core G S r) (x : V) :
    degIn G S x + degIn G (near G S) x + degIn G (far G S) x = k :=
  (q.split h (G.N x)).trans (h.deg x)

theorem Core.first_row (h : Moore G k) (q : Core G S r) (p : x ∈ S) :
    degIn G S x = r ∧ degIn G (near G S) x = k-r ∧ degIn G (far G S) x = 0 := by
  have z : degIn G (far G S) x = 0 := by
    rw [degIn,card_eq_zero]
    by_contra t
    obtain ⟨a,t⟩ := Finset.nonempty_iff_ne_empty.mpr t
    obtain ⟨e,i⟩ := mem_inter.mp t
    have m : 0 < degIn G S a := card_pos.mpr ⟨x, mem_inter.mpr ⟨G.sym e,p⟩⟩
    exact (Nat.ne_of_gt m) (mem_far.mp i).2
  have t := q.layer_sum h x
  have u := q.reg x p
  omega

theorem Core.outer_identity (h : Moore G k) (q : Core G S r) (p : x ∉ S) :
    degIn G S x * r + degIn G (near G S) x + degIn G S x = r^2+1 := by
  have u : ∑ a ∈ S, ((if a ∈ G.N x then 1 else 0) + degIn G (G.N x) a) = S.card := by
    calc
      _ = ∑ _a ∈ S, (1:ℕ) := by
        apply sum_congr rfl
        intro a i
        have e := h.unique x a (by rintro rfl; exact p i)
        rw [routes,inter_comm] at e
        exact e
      _ = _ := by simp
  rw [sum_add_distrib,sum_boole,Nat.cast_id,q.incidence h,q.size] at u
  have j : (S.filter fun a => a ∈ G.N x).card = degIn G S x := by
    unfold degIn
    rw [inter_comm]
    rfl
  rw [j,add_comm] at u
  exact u

theorem Core.second_row (h : Moore G k) (q : Core G S r) (p : x ∈ near G S) :
    degIn G S x = 1 ∧ degIn G (near G S) x = r^2-r ∧
      degIn G (far G S) x = k+r-(r^2+1) := by
  obtain ⟨a,b⟩ := mem_near.mp p
  have f := q.outer_identity h a
  rw [b,one_mul] at f
  have d := q.layer_sum h x
  omega

theorem Core.third_row (h : Moore G k) (q : Core G S r) (p : x ∈ far G S) :
    degIn G S x = 0 ∧ degIn G (near G S) x = r^2+1 ∧ degIn G (far G S) x = k-(r^2+1) ∧
    r^2+1 ≤ k := by
  obtain ⟨a,b⟩ := mem_far.mp p
  have f := q.outer_identity h a
  rw [b,zero_mul] at f
  have d := q.layer_sum h x
  omega

theorem Core.sizes (h : Moore G k) (q : Core G S r) (lt : r < k) :
    (near G S).card = (r^2+1)*(k-r) ∧ (far G S).card = (k-r)*(k+r-(r^2+1)) ∧
    r^2+1 ≤ k+r := by
  obtain ⟨x,p⟩ := card_pos.mp (show 0 < S.card by rw [q.size];omega)
  have n := row G x
  have z : ∑ y ∈ others x, routes G x y = (others x).card := by
    calc
      _ = ∑ _y ∈ others x,(1:ℕ) := sum_congr rfl fun y i => h.unique x y (mem_erase.mp i).1.symm
      _ = _ := by simp
  rw [z] at n
  simp only [h.deg,sum_const,smul_eq_mul] at n
  have total : Fintype.card V = k^2+1 := by
    have g : (others x).card+1=Fintype.card V := by
      simpa [others] using card_erase_add_one (mem_univ x)
    rw [←g,n,pow_two]
  have part := q.split h univ
  have inc := q.incidence h univ
  simp only [univ_inter,card_univ,q.size,total] at part
  simp only [degIn,inter_univ,h.deg,sum_const,smul_eq_mul,univ_inter,q.size] at inc
  have a : (near G S).card = (r^2+1)*(k-r) := by rw [Nat.mul_sub];omega
  have pos : 0 < (near G S).card := by rw [a]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨y,iy⟩ := card_pos.mp pos
  have f := q.outer_identity h (mem_near.mp iy).1
  rw [(mem_near.mp iy).2,one_mul] at f
  have g := q.layer_sum h y
  rw [(mem_near.mp iy).2] at g
  have b : r^2+1 ≤ k+r := by omega
  refine ⟨a,?_,b⟩
  apply Nat.add_right_cancel (m := (r^2+1)*(k-r))
  rw [a] at part
  rw [mul_comm (r^2+1) (k-r),←mul_add,Nat.sub_add_cancel b]
  have u : (k-r)*(k+r)+r^2 = k^2 := by
    nlinarith only [congrArg (fun t : ℕ => t*(k+r)) (Nat.sub_add_cancel lt.le)]
  rw [mul_comm (r^2+1) (k-r)] at part
  omega

#print axioms Core.complete
#print axioms Core.thin
#print axioms Core.first_row
#print axioms Core.second_row
#print axioms Core.third_row
#print axioms Core.sizes

theorem mem_far_iff : x ∈ far G S ↔ x ∉ S ∧ ∀ a ∈ S, x ∉ G.N a := by
  rw [mem_far]
  apply and_congr_right
  intro _
  rw [degIn,card_eq_zero]
  constructor
  · intro e a i p
    have t : a ∈ G.N x ∩ S := mem_inter.mpr ⟨G.sym p,i⟩
    rw [e] at t
    simp at t
  · intro f
    ext a
    constructor
    · intro i; exact (f a (mem_inter.mp i).2 (G.sym (mem_inter.mp i).1)).elim
    · simp

def fiber (G : Net V) (S : Finset V) (a : V) := G.N a \ S

omit [Fintype V] in
theorem Core.fiber_size (h : Moore G k) (q : Core G S r) (i : a ∈ S) :
    (fiber G S a).card = k-r := by
  have t := card_sdiff_add_card_inter (G.N a) S
  change (fiber G S a).card + degIn G S a = _ at t
  rw [q.reg a i,h.deg] at t
  omega

theorem transversal (h : Moore G k) (p : x ∈ far G S) (i : a ∈ S) :
    ∃! y, y ∈ fiber G S a ∧ y ∈ G.N x := by
  obtain ⟨n,m⟩ := mem_far_iff.mp p
  have d : a ≠ x := by rintro rfl; exact n i
  obtain ⟨y,u,v⟩ := h.via d (m a i)
  exact ⟨y,⟨mem_sdiff.mpr ⟨u, fun t => m y t (G.sym v)⟩,v⟩,
    fun _ t => h.only d (mem_sdiff.mp t.1).1 t.2 u v⟩

omit [Fintype V] in
theorem Core.fiber_matches (h : Moore G k) (q : Core G S r)
    (i : a ∈ S) (j : b ∈ S) (p : x ∈ fiber G S a) :
    degIn G (fiber G S b) x = if a = b ∨ b ∈ G.N a then 0 else 1 := by
  obtain ⟨e,n⟩ := mem_sdiff.mp p
  have d : x ≠ b := by rintro rfl; exact n j
  have one (z : V) (u : z ∈ G.N x) (t : z ∈ S) : z = a :=
    card_le_one.mp (q.thin h n) z (mem_inter.mpr ⟨u,t⟩) a (mem_inter.mpr ⟨G.sym e,i⟩)
  unfold degIn
  split
  · next bad =>
      rw [card_eq_zero]
      by_contra f
      obtain ⟨y,l⟩ := Finset.nonempty_iff_ne_empty.mpr f
      obtain ⟨u,v⟩ := mem_inter.mp l
      obtain ⟨t,w⟩ := mem_sdiff.mp v
      rcases bad with rfl|bad
      · exact h.triangle e t u
      · exact w ((h.only d (G.sym e) (G.sym bad) u t) ▸ i)
  · next ok =>
      obtain ⟨y,u,v⟩ := h.via d (fun t => ok (.inl (one b t j).symm))
      have w : y ∉ S := by
        intro hy
        have g := one y u hy
        exact ok (.inr (G.sym (g ▸ v)))
      rw [card_eq_one]
      refine ⟨y,?_⟩
      ext z
      rw [mem_inter,mem_singleton]
      exact ⟨fun t => h.only d t.1 (mem_sdiff.mp t.2).1 u v,
        by rintro rfl; exact ⟨u,mem_sdiff.mpr ⟨v,w⟩⟩⟩
#print axioms Core.fiber_size
#print axioms transversal
#print axioms Core.fiber_matches

/-- One distinguished core S, plus P further cores mutually separated by distance 2. -/
structure Pack (G : Net V) (S : Finset V) (P : Finset (Finset V)) (r : ℕ) : Prop where
  base : Core G S r
  core : ∀ W ∈ P, Core G W r
  away : ∀ W ∈ P, W ⊆ far G S
  separate : ∀ W ∈ P, ∀ U ∈ P, W ≠ U → W ⊆ far G U

variable {P : Finset (Finset V)}
def remainder (G : Net V) (S : Finset V) (P : Finset (Finset V)) :=
  far G S \ P.biUnion id

theorem Pack.count (p : Pack G S P r) :
    (P.biUnion id).card = P.card * (r^2+1) := by
  have a : (P : Set (Finset V)).PairwiseDisjoint id := by
    intro W w U u n
    rw [Function.onFun]
    exact disjoint_left.mpr fun _ i j => (mem_far.mp (p.separate W w U u n i)).1 j
  rw [card_biUnion a]
  calc
    _ = ∑ _W ∈ P, (r^2+1) := sum_congr rfl fun W i => (p.core W i).size
    _ = _ := by simp

theorem Pack.remainder_card (h : Moore G (r^2+r+1)) (p : Pack G S P r) :
    (remainder G S P).card + P.card * (r^2+1) = 2*r * (r^2+1) := by
  have sub : P.biUnion id ⊆ far G S := by
    intro x i
    obtain ⟨W,w,xw⟩ := mem_biUnion.mp i
    exact p.away W w xw
  have t := (p.base.sizes h (by omega)).2.1
  rw [show r^2+r+1-r=r^2+1 by omega,show r^2+r+1+r-(r^2+1)=2*r by omega] at t
  rw [remainder,←p.count,card_sdiff_add_card_eq_card sub,t,mul_comm]

theorem Pack.bound (h : Moore G (r^2+r+1)) (p : Pack G S P r) :
    P.card + 1 ≤ 2*r + 1 := by
  have g := p.remainder_card h
  have b : P.card ≤ 2*r := Nat.le_of_mul_le_mul_right (by omega : P.card * (r^2+1) ≤ 2*r*(r^2+1))
    (by omega)
  omega

/-- A second core cannot have any edge to the rest of the far layer. -/
theorem Pack.closed (h : Moore G (r^2+r+1)) (p : Pack G S P r) (w : T ∈ P)
    (i : x ∈ T) : G.N x ∩ far G S = G.N x ∩ T := by
  refine (eq_of_subset_of_card_le (inter_subset_inter (Subset.refl (G.N x)) (p.away T w)) ?_).symm
  change degIn G (far G S) x ≤ degIn G T x
  rw [(p.base.third_row h (p.away T w i)).2.2.1,(p.core T w).reg x i]
  omega

theorem Pack.free (h : Moore G (r^2+r+1)) (p : Pack G S P r) (w : T ∈ P) :
    remainder G S P ⊆ far G T := by
  intro x i
  obtain ⟨z,u⟩ := mem_sdiff.mp i
  have n : x ∉ T := fun j => u (mem_biUnion.mpr ⟨T,w,j⟩)
  refine mem_far_iff.mpr ⟨n,?_⟩
  intro y t xy
  have a : x ∈ G.N y ∩ far G S := mem_inter.mpr ⟨xy,z⟩
  rw [p.closed h w t] at a
  exact n (mem_inter.mp a).2

theorem Pack.regular (h : Moore G (r^2+r+1)) (p : Pack G S P r) (i : x ∈ remainder G S P) :
    degIn G (remainder G S P) x = r := by
  have n := (mem_sdiff.mp i).1
  have eq : G.N x ∩ remainder G S P = G.N x ∩ far G S := by
    apply Subset.antisymm (inter_subset_inter (Subset.refl _) sdiff_subset)
    intro y j
    obtain ⟨e,u⟩ := mem_inter.mp j
    refine mem_inter.mpr ⟨e,mem_sdiff.mpr ⟨u,?_⟩⟩
    intro t
    obtain ⟨W,w,wy⟩ := mem_biUnion.mp t
    exact (mem_far_iff.mp (p.free h w i)).2 y wy (G.sym e)
  unfold degIn
  rw [eq]
  have v := (p.base.third_row h n).2.2.1
  unfold degIn at v
  omega

/-- The possible extra cores are the cores inside the residual regular graph. -/
def Extra (G : Net V) (S : Finset V) (P : Finset (Finset V)) (r : ℕ) (W : Finset V) :=
  Core G W r ∧ W ⊆ far G S ∧ ∀ T ∈ P, W ⊆ far G T

theorem Pack.candidates (h : Moore G (r^2+r+1)) (p : Pack G S P r) (W : Finset V) :
    Extra G S P r W ↔ Core G W r ∧ W ⊆ remainder G S P := by
  constructor
  · rintro ⟨u,a,b⟩
    refine ⟨u,?_⟩
    intro x i
    refine mem_sdiff.mpr ⟨a i,?_⟩
    intro t
    obtain ⟨U,j,v⟩ := mem_biUnion.mp t
    exact (mem_far.mp (b U j i)).1 v
  · rintro ⟨u,a⟩
    exact ⟨u,a.trans sdiff_subset, fun _ w => a.trans (p.free h w)⟩

theorem Pack.fill (h : Moore G (r^2+r+1)) (p : Pack G S P r) (m : P.card + 1 = 2*r) :
    ∃! W, Extra G S P r W := by
  have a : (remainder G S P).card = r^2+1 := by
    have t := p.remainder_card h
    rw [←m,add_mul,one_mul] at t
    omega
  refine ⟨remainder G S P,(p.candidates h _).mpr ⟨⟨a,fun _ i => p.regular h i⟩,
    Subset.refl _⟩,?_⟩
  intro W w
  obtain ⟨u,b⟩ := (p.candidates h W).mp w
  exact eq_of_subset_of_card_le b (by rw [a,u.size])

theorem quotient57 (h : Moore G 57) (q : Core G S 7) :
    S.card = 50 ∧ (near G S).card = 2500 ∧ (far G S).card = 700 ∧
    (∀ x ∈ S, degIn G S x = 7 ∧ degIn G (near G S) x = 50 ∧ degIn G (far G S) x = 0) ∧
    (∀ x ∈ near G S, degIn G S x = 1 ∧ degIn G (near G S) x = 42 ∧ degIn G (far G S) x = 14) ∧
    (∀ x ∈ far G S, degIn G S x = 0 ∧ degIn G (near G S) x = 50 ∧ degIn G (far G S) x = 7) := by
  obtain ⟨s,t,_⟩ := q.sizes h (by decide)
  refine ⟨q.size,s,t,fun _ i => q.first_row h i,fun _ i => q.second_row h i,?_⟩
  intro x i
  obtain ⟨a,b,c,_⟩ := q.third_row h i
  exact ⟨a,b,c⟩

theorem completion57 (h : Moore G 57) (p : Pack G S P 7) :
    P.card + 1 ≤ 15 ∧ (P.card = 13 → ∃! W, Extra G S P 7 W) :=
  ⟨p.bound h,fun m => p.fill h (by omega)⟩

#print axioms Pack.count
#print axioms Pack.remainder_card
#print axioms Pack.bound
#print axioms Pack.closed
#print axioms Pack.free
#print axioms Pack.regular
#print axioms Pack.candidates
#print axioms Pack.fill
#print axioms quotient57
#print axioms completion57

/-- All candidate cores away from one fixed set. -/
noncomputable def companions (G : Net V) (S : Finset V) (r : ℕ) : Finset (Finset V) := by
  classical
  exact univ.filter fun W => Core G W r ∧ W ⊆ far G S

@[simp] theorem mem_companions : T ∈ companions G S r ↔ Core G T r ∧ T ⊆ far G S := by
  classical
  simp [companions]

theorem Core.companion_closed (h : Moore G (r^2+r+1)) (q : Core G S r)
    (c : T ∈ companions G S r) (i : x ∈ T) (j : y ∈ far G S) (e : y ∈ G.N x) : y ∈ T := by
  obtain ⟨t,a⟩ := mem_companions.mp c
  have g : G.N x ∩ far G S = G.N x ∩ T := by
    refine (eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) a) ?_).symm
    change degIn G (far G S) x ≤ degIn G T x
    rw [(q.third_row h (a i)).2.2.1,t.reg x i]
    omega
  exact (mem_inter.mp (show y ∈ G.N x ∩ T by rw [←g]; exact mem_inter.mpr ⟨e,j⟩)).2

theorem Core.companion_eq (h : Moore G (r^2+r+1)) (q : Core G S r)
    {U : Finset V} (a : T ∈ companions G S r) (b : U ∈ companions G S r)
    (i : x ∈ T) (j : x ∈ U) : T = U := by
  obtain ⟨t,f⟩ := mem_companions.mp a
  obtain ⟨u,_⟩ := mem_companions.mp b
  refine eq_of_subset_of_card_le ?_ (by rw [u.size,t.size])
  intro y l
  by_cases m : y = x
  · exact m.symm ▸ j
  by_cases e : y ∈ G.N x
  · exact q.companion_closed h b j (f l) e
  have g := t.complete h i l m
  rw [internal,if_neg e,zero_add,degIn] at g
  obtain ⟨z,p⟩ := card_pos.mp (show 0 < (G.N y ∩ (G.N x ∩ T)).card by omega)
  obtain ⟨v,w⟩ := mem_inter.mp p
  have s := q.companion_closed h b j (f (mem_inter.mp w).2) (mem_inter.mp w).1
  exact q.companion_closed h b s (f l) (G.sym v)

theorem Core.all_pack (h : Moore G (r^2+r+1)) (q : Core G S r) :
    Pack G S (companions G S r) r := by
  refine ⟨q,fun _ c => (mem_companions.mp c).1,fun _ c => (mem_companions.mp c).2,?_⟩
  intro W w U u d x i
  have v : x ∉ U := fun j => d (q.companion_eq h w u i j)
  refine mem_far_iff.mpr ⟨v,?_⟩
  intro y j e
  exact v (q.companion_closed h u j ((mem_companions.mp w).2 i) e)

theorem Core.pack_iff (h : Moore G (r^2+r+1)) (q : Core G S r) :
    Pack G S P r ↔ P ⊆ companions G S r := by
  constructor
  · intro p W w
    exact mem_companions.mpr ⟨p.core W w,p.away W w⟩
  · intro a
    have p := q.all_pack h
    exact ⟨q,fun _ w => p.core _ (a w),fun _ w => p.away _ (a w),
      fun _ w _ u => p.separate _ (a w) _ (a u)⟩

theorem Core.count_gap (h : Moore G (r^2+r+1)) (q : Core G S r) :
    (companions G S r).card + 1 ≤ 2*r+1 ∧ (companions G S r).card + 1 ≠ 2*r := by
  have p := q.all_pack h
  refine ⟨p.bound h,?_⟩
  intro m
  obtain ⟨W,⟨t,a,b⟩,_⟩ := p.fill h m
  have c : W ∈ companions G S r := mem_companions.mpr ⟨t,a⟩
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < W.card by rw [t.size];omega)
  exact (mem_far.mp (b W c i)).1 i

theorem maximal57 (h : Moore G 57) (q : Core G S 7) :
    (Pack G S P 7 ↔ P ⊆ companions G S 7) ∧
    ((companions G S 7).card + 1 ≤ 13 ∨ (companions G S 7).card + 1 = 15) := by
  have g := q.count_gap h
  exact ⟨q.pack_iff h,by omega⟩
#print axioms Core.companion_eq
#print axioms Core.all_pack
#print axioms Core.pack_iff
#print axioms Core.count_gap
#print axioms maximal57

/-- Each separated core sees the same set of rows. -/
theorem Core.common_near (h : Moore G (r^2+r+1)) (q : Core G S r)
    (t : T ∈ companions G S r) : near G T = near G S := by
  have u := (mem_companions.mp t).1
  refine eq_of_subset_of_card_le ?_ ((q.sizes h (by omega)).1.trans
    (u.sizes h (by omega)).1.symm).le
  intro x i
  obtain ⟨n,a⟩ := mem_near.mp i
  obtain ⟨y,b⟩ := card_pos.mp (show 0 < (G.N x ∩ T).card by change 0 < degIn G T x;omega)
  obtain ⟨e,j⟩ := mem_inter.mp b
  have m : x ∉ S := fun v => (mem_far_iff.mp ((mem_companions.mp t).2 j)).2 x v e
  have f : x ∉ far G S := fun l => n (q.companion_closed h t j l (G.sym e))
  rw [mem_far] at f
  have nz : degIn G S x ≠ 0 := fun a => f ⟨m,a⟩
  have s := q.thin h m
  exact mem_near.mpr ⟨m,by omega⟩

theorem away_sym (a : S ⊆ far G T) : T ⊆ far G S := by
  intro x i
  refine mem_far_iff.mpr ⟨fun v => (mem_far.mp (a v)).1 i,?_⟩
  exact fun y j e => (mem_far_iff.mp (a j)).2 x i (G.sym e)

noncomputable def columns (G : Net V) (S : Finset V) (r : ℕ) := insert S (companions G S r)

theorem Core.column_facts (h : Moore G (r^2+r+1)) (q : Core G S r)
    (t : T ∈ columns G S r) : Core G T r ∧ near G T = near G S := by
  rcases mem_insert.mp t with e|a
  · subst T; exact ⟨q,rfl⟩
  exact ⟨(mem_companions.mp a).1,q.common_near h a⟩

theorem Core.column_away (h : Moore G (r^2+r+1)) (q : Core G S r)
    {U : Finset V} (t : T ∈ columns G S r) (u : U ∈ columns G S r) (d : T ≠ U) :
    T ⊆ far G U := by
  rcases mem_insert.mp t with e|a <;> rcases mem_insert.mp u with f|b
  · exact (d (e.trans f.symm)).elim
  · subst T; exact away_sym (mem_companions.mp b).2
  · subst U; exact (mem_companions.mp a).2
  exact (q.all_pack h).separate T a U b d

/-- A row is a vertex in the common near layer. Its symbol in column T
is its unique neighbor in T. Each pair of symbols occurs in one row. -/
def Orthogonal (G : Net V) (S : Finset V) (r : ℕ) :=
  (near G S).card = (r^2+1)^2 ∧
  (∀ T ∈ columns G S r, T.card = r^2+1 ∧ ∀ x ∈ near G S, degIn G T x = 1) ∧
  (∀ T ∈ columns G S r, ∀ U ∈ columns G S r, T ≠ U →
    ∀ a ∈ T, ∀ b ∈ U, ∃! x, x ∈ near G S ∧ x ∈ G.N a ∧ x ∈ G.N b)

theorem Core.array (h : Moore G (r^2+r+1)) (q : Core G S r) : Orthogonal G S r := by
  refine ⟨?_,?_,?_⟩
  · rw [(q.sizes h (by omega)).1,show r^2+r+1-r=r^2+1 by omega,pow_two (r^2+1)]
  · intro T t
    obtain ⟨c,e⟩ := q.column_facts h t
    refine ⟨c.size,?_⟩
    rw [←e]
    exact fun _ i => (mem_near.mp i).2
  intro T t U u d a i b j
  obtain ⟨n,p⟩ := mem_far_iff.mp (q.column_away h u t d.symm j)
  have m : a ≠ b := by rintro rfl; exact n i
  obtain ⟨x,e,f⟩ := h.via m (p a i)
  have o : x ∉ T := fun l => p x l (G.sym f)
  obtain ⟨c,rwNear⟩ := q.column_facts h t
  have lt : 0 < degIn G T x := card_pos.mpr ⟨a,mem_inter.mpr ⟨G.sym e,i⟩⟩
  have le := c.thin h o
  have w : x ∈ near G T := mem_near.mpr ⟨o,by omega⟩
  exact ⟨x,⟨rwNear ▸ w,e,f⟩,fun _ g => h.only m g.2.1 g.2.2 e f⟩

theorem array57 (h : Moore G 57) (p : Pack G S P 7) (n : P.card = 13) :
    (columns G S 7).card = 15 ∧ Orthogonal G S 7 := by
  obtain ⟨f,g⟩ := maximal57 (P:=P) h p.base
  have t := card_le_card (f.mp p)
  have a : S ∉ companions G S 7 := by
    intro i
    obtain ⟨x,j⟩ := card_pos.mp (show 0<S.card by rw [p.base.size];omega)
    exact (mem_far.mp ((mem_companions.mp i).2 j)).1 j
  refine ⟨?_,p.base.array h⟩
  rw [columns,card_insert_of_not_mem a]
  omega

#print axioms Core.common_near
#print axioms Core.column_away
#print axioms Core.array
#print axioms array57
end Shortcuts.Horizon.Embedded

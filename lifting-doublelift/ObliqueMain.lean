import TransferMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)
variable (b : B ∈ L) (g : Arm107 C x B A)
variable {H J K M : Large G} {p q r a c : V}
abbrev I129 := Fin 6
def twin129 (i : I129) : I129 := i + 3
def bit129 (i : I129) : ℕ := if i.val < 3 then 0 else 1
def act129 (a b c : I129) : I129 → I129 :=
  ![a,b,c,twin129 a,twin129 b,twin129 c]
theorem finite129 : ∀ a b c : I129, (bit129 a + bit129 b + bit129 c) % 2 = 1 →
    let f := act129 a b c
    (∀ i, f i ≠ i) → (∀ i, f (f i) = i → f i = twin129 i) →
    (∀ i j, f i = f j → i = j) → ∀ i, f (f (f i)) = twin129 i := by
  decide

omit [Fintype V] [Nonempty V] in
theorem peel129 (X : Finset V) (m : V → V) (a : V) (p : a ∈ X)
    (cl : ∀ y ∈ X, m y ∈ X) (inv : ∀ y ∈ X, m (m y) = y) (no : ∀ y ∈ X, y ≠ m y) :
    (X \ {a,m a}).card = X.card - 2 ∧ ∀ y ∈ X \ {a,m a}, m y ∈ X \ {a,m a} := by
  constructor
  · rw [card_sdiff (insert_subset p (singleton_subset_iff.mpr (cl _ p)))]
    simp [no _ p]
  intro y e
  obtain ⟨r,o⟩ := mem_sdiff.mp e
  refine mem_sdiff.mpr ⟨cl _ r,fun l => o ?_⟩
  rcases mem_insert.mp l with h1|h2
  · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((inv _ r).symm.trans (congrArg m h1))))
  exact mem_insert.mpr (Or.inl ((inv _ r).symm.trans ((congrArg m (mem_singleton.mp h2)).trans (inv _ p))))

omit [Fintype V] [Nonempty V] in
theorem label129 (X : Finset V) (sz : X.card = 6) (m : V → V)
    (cl : ∀ y ∈ X, m y ∈ X) (inv : ∀ y ∈ X, m (m y) = y) (no : ∀ y ∈ X, y ≠ m y) :
    ∃ e : I129 → V, univ.image e = X ∧ Function.Injective e ∧ ∀ i, e (twin129 i) = m (e i) := by
  obtain ⟨a,pa⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨s1,h1⟩ := peel129 X m a pa cl inv no
  obtain ⟨b,pb⟩ := card_pos.mp (show 0 < (X \ {a,m a}).card by omega)
  obtain ⟨s2,h2⟩ := peel129 _ m b pb h1 (fun _ p => inv _ (mem_sdiff.mp p).1)
    (fun _ p => no _ (mem_sdiff.mp p).1)
  obtain ⟨c,pc⟩ := card_pos.mp (show 0 < ((X \ {a,m a}) \ {b,m b}).card by omega)
  have cm := h2 _ pc
  have bc := (mem_sdiff.mp pb).1
  have cc := (mem_sdiff.mp (mem_sdiff.mp pc).1).1
  have last : (X \ {a,m a}) \ {b,m b} = {c,m c} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset pc (singleton_subset_iff.mpr cm))
    simp [no _ cc]; omega
  let e : I129 → V := ![a,b,c,m a,m b,m c]
  have eq : univ.image e = X := by
    ext z
    constructor
    · intro l
      obtain ⟨i,_,rfl⟩ := mem_image.mp l
      fin_cases i
      · exact pa
      · exact bc
      · exact cc
      · exact cl _ pa
      · exact cl _ bc
      · exact cl _ cc
    intro l
    by_cases o : z ∈ ({a,m a} : Finset V)
    · rcases mem_insert.mp o with rfl|u
      · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
      exact mem_image.mpr ⟨3,mem_univ _,(mem_singleton.mp u).symm⟩
    by_cases j : z ∈ ({b,m b} : Finset V)
    · rcases mem_insert.mp j with rfl|u
      · exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
      exact mem_image.mpr ⟨4,mem_univ _,(mem_singleton.mp u).symm⟩
    have q : z ∈ ({c,m c} : Finset V) := last ▸ mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨l,o⟩,j⟩
    rcases mem_insert.mp q with rfl|u
    · exact mem_image.mpr ⟨2,mem_univ _,rfl⟩
    exact mem_image.mpr ⟨5,mem_univ _,(mem_singleton.mp u).symm⟩
  have inj : Set.InjOn e ↑(univ : Finset I129) := card_image_iff.mp (by rw [eq,sz];decide)
  refine ⟨e,eq,fun _ _ l => inj (mem_univ _) (mem_univ _) l,?_⟩
  intro i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact (inv _ pa).symm
  · exact (inv _ bc).symm
  · exact (inv _ cc).symm
#print axioms finite129
#print axioms label129

omit [Fintype V] [Nonempty V] in
theorem parity129 (X Y : Finset V) (sz : X.card = 6) (m : V → V)
    (cl : ∀ y ∈ X, m y ∈ X) (inv : ∀ y ∈ X, m (m y) = y) (no : ∀ y ∈ X, y ≠ m y)
    (g : V → V → V)
    (orbit : ∀ y ∈ X, Y.image (fun j => g j y) = X)
    (yi : ∀ y ∈ X, Set.InjOn (fun j => g j y) ↑Y)
    (gi : ∀ j ∈ Y, Set.InjOn (g j) ↑X)
    (comm : ∀ j ∈ Y, ∀ y ∈ X, g j (m y) = m (g j y))
    (fixed : ∀ j ∈ Y, ∀ y ∈ X, g j y = y → ∀ z ∈ X, g j z = z)
    (rev : ∀ j ∈ Y, ∀ y ∈ X, g j y ≠ y → g j (g j y) = y → g j y = m y) :
    ∃ j ∈ Y, ∀ y ∈ X, g j (g j (g j y)) = m y := by
  obtain ⟨e,eq,inj,cp⟩ := label129 X sz m cl inv no
  have em (i : I129) : e i ∈ X := eq ▸ mem_image_of_mem e (mem_univ i)
  have lift' (j : V) (i : I129) : ∃ k : I129, j ∈ Y → e k = g j (e i) := by
    by_cases t : j ∈ Y
    · have r : g j (e i) ∈ X := by
        rw [←orbit (e i) (em i)]
        exact mem_image_of_mem (fun a => g a (e i)) t
      rw [←eq] at r
      obtain ⟨k,_,u⟩ := mem_image.mp r
      exact ⟨k,fun _ => u⟩
    exact ⟨0,fun l => False.elim (t l)⟩
  choose a ha using lift'
  have total (i : I129) : ∑ j ∈ Y, bit129 (a j i) = 3 := by
    have l : Set.InjOn (fun j => a j i) ↑Y := by
      intro j p k q r
      exact yi _ (em i) p q ((ha j i p).symm.trans ((congrArg e r).trans (ha k i q)))
    have u : Y.image (fun j => a j i) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn l,←card_image_of_injOn (yi _ (em i)),orbit _ (em i),sz]
      decide
    have h' := sum_image (f := bit129) l
    rw [u] at h'
    exact h'.symm.trans (by decide)
  let weight := fun j => bit129 (a j 0)+bit129 (a j 1)+bit129 (a j 2)
  have odd : ∃ j ∈ Y, weight j % 2 = 1 := by
    by_contra! o
    have sum : ∑ j ∈ Y, weight j = 9 := by
      unfold weight
      rw [sum_add_distrib,sum_add_distrib,total,total,total]
    have d : ∑ j ∈ Y, weight j = ∑ j ∈ Y, 2*(weight j / 2) :=
      sum_congr rfl fun j l => by have := o j l; omega
    rw [sum,←mul_sum] at d
    omega
  obtain ⟨j,l,w⟩ := odd
  have hc (i : I129) : a j (twin129 i) = twin129 (a j i) := by
    apply inj
    rw [ha _ _ l,cp,cp,ha _ _ l,comm j l _ (em i)]
  have act : act129 (a j 0) (a j 1) (a j 2) = a j := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact (hc 0).symm
    · exact (hc 1).symm
    · exact (hc 2).symm
  have cube := finite129 _ _ _ w
  rw [act] at cube
  have n (i : I129) : a j i ≠ i := by
    intro f
    have id' (k : I129) : a j k = k := inj ((ha _ _ l).trans
      (fixed j l _ (em i) ((ha _ _ l).symm.trans (congrArg e f)) _ (em k)))
    unfold weight at w
    rw [id',id',id'] at w
    exact (by decide : (bit129 0+bit129 1+bit129 2)%2 ≠ 1) w
  have r (i : I129) (d : a j (a j i) = i) : a j i = twin129 i := by
    apply inj
    rw [ha _ _ l,cp]
    apply rev j l _ (em i)
    · exact fun u => n i (inj ((ha _ _ l).trans u))
    rw [←ha j i l,←ha j (a j i) l,d]
  have u (i k : I129) (v : a j i = a j k) : i = k :=
    inj (gi j l (em i) (em k) ((ha j i l).symm.trans ((congrArg e v).trans (ha j k l))))
  refine ⟨j,l,?_⟩
  intro y q
  rw [←eq] at q
  obtain ⟨i,_,rfl⟩ := mem_image.mp q
  rw [←ha j i l,←ha j (a j i) l,←ha j (a j (a j i)) l,cube n r u,cp]
#print axioms parity129
end Shortcuts.Horizon.Trade

import Mathlib

/- The plane gap for the parameters of PG(3,q). No field assumption. -/
open Finset
noncomputable section
namespace PlaneGap
variable {X : Type} [DecidableEq X]
abbrev R (q : ℕ) := q^2 + q + 1
abbrev V (q : ℕ) := q^3 + q^2 + q + 1
abbrev Fam (X : Type) := Finset (Finset X)
def star (F : Fam X) (x : X) := F.filter fun A => x ∈ A
def blocksOn (F : Fam X) (b : Finset X) := F.filter fun A => b ⊆ A
def pencil (L : Fam X) (x : X) (B : Finset X) :=
  (star L x).filter fun l => l ⊆ B
def Flat (L : Fam X) (B : Finset X) :=
  ∀ ⦃l⦄, l ∈ L → ∀ ⦃a b : X⦄, a ∈ l → b ∈ l → a ≠ b → a ∈ B → b ∈ B → l ⊆ B

@[simp] lemma ms {A : Finset X} {F : Fam X} {x : X} :
    A ∈ star F x ↔ A ∈ F ∧ x ∈ A := mem_filter
@[simp] lemma mo {A b : Finset X} {F : Fam X} :
    A ∈ blocksOn F b ↔ A ∈ F ∧ b ⊆ A := mem_filter
@[simp] lemma mp {l B : Finset X} {F : Fam X} {x : X} :
    l ∈ pencil F x B ↔ (l ∈ F ∧ x ∈ l) ∧ l ⊆ B := by simp [pencil]

lemma inc (F : Fam X) (B : Finset X) :
    ∑ A ∈ F, #(B ∩ A) = ∑ x ∈ B, #(star F x) := by
  classical
  have e : ∀ A : Finset X, B ∩ A = B.filter (fun x => x ∈ A) := by intro A; ext; simp
  simp only [star, card_filter, e]
  rw [sum_comm]

omit [DecidableEq X] in
lemma one {s : Finset X} {x : X} (hx : x ∈ s) (u : ∀ y ∈ s, y = x) :
    #s = 1 := card_eq_one.mpr ⟨x, Subset.antisymm
      (fun y hy => mem_singleton.mpr (u y hy)) (singleton_subset_iff.mpr hx)⟩

omit [DecidableEq X] in
lemma two {s : Finset X} (h : 2 ≤ #s) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b :=
  one_lt_card.mp h

lemma total_bound {α : Type} {s : Finset α} {f : α → ℕ} {n : ℕ}
    (h : ∀ a ∈ s, f a ≤ n) : ∑ a ∈ s, f a ≤ #s * n := by
  simpa using (sum_le_sum h : ∑ a ∈ s, f a ≤ ∑ _a ∈ s, n)

variable [Fintype X] {q : ℕ} {L P : Fam X}
structure Design (q : ℕ) (L P : Fam X) : Prop where
  hq : 2 ≤ q
  size : Fintype.card X = V q
  len : ∀ ⦃l⦄, l ∈ L → #l = q+1
  join : ∀ ⦃a b : X⦄, a ≠ b → ∃ l ∈ L, a ∈ l ∧ b ∈ l
  uniq : ∀ ⦃l m⦄, l ∈ L → m ∈ L → ∀ ⦃a b : X⦄,
    a ∈ l → b ∈ l → a ∈ m → b ∈ m → a ≠ b → l = m
  planes : ∀ H, H ∈ P ↔ #H = R q ∧ Flat L H

namespace Design
variable (D : Design q L P) {l m H K B : Finset X} {x y : X}
include D

omit [DecidableEq X] in
lemma plen (h : H ∈ P) : #H = R q := ((D.planes H).mp h).1
omit [DecidableEq X] in
lemma flat (h : H ∈ P) : Flat L H := ((D.planes H).mp h).2

lemma through (h : Flat L B) (hx : x ∈ B) (hy : y ∈ B) (ne : y ≠ x) :
    #(star (pencil L x B) y) = 1 := by
  obtain ⟨l, hl, a, b⟩ := D.join ne
  apply one (x := l)
  · exact ms.mpr ⟨mp.mpr ⟨⟨hl,b⟩,h hl a b ne hy hx⟩,a⟩
  intro k hk
  obtain ⟨hk, u⟩ := ms.mp hk
  obtain ⟨⟨hk,v⟩,_⟩ := mp.mp hk
  exact D.uniq hk hl u v a b ne

lemma replicate (h : Flat L B) (hx : x ∈ B) :
    #(pencil L x B) * q + 1 = #B := by
  have eq := inc (pencil L x B) (B.erase x)
  have a : ∀ l ∈ pencil L x B, #(B.erase x ∩ l) = q := by
    intro l hl
    obtain ⟨⟨hl, xl⟩, sub⟩ := mp.mp hl
    have e : B.erase x ∩ l = l.erase x := by
      ext y
      simp only [mem_inter, mem_erase]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,sub t.2⟩,t.2⟩⟩
    rw [e, card_erase_of_mem xl, D.len hl]
    omega
  have b : ∀ y ∈ B.erase x, #(star (pencil L x B) y) = 1 :=
    fun y hy => D.through h hx (mem_erase.mp hy).2 (mem_erase.mp hy).1
  rw [sum_congr rfl a, sum_congr rfl b] at eq
  simp only [sum_const, smul_eq_mul, mul_one] at eq
  rw [eq, card_erase_add_one hx]

lemma rays (x : X) : #(star L x) = R q := by
  have eq := D.replicate (B := univ) (fun _ _ _ _ _ _ _ _ _ => subset_univ _) (mem_univ x)
  have hp := D.hq
  simp [pencil, D.size] at eq
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q by omega)
  unfold R
  nlinarith

lemma pencilCount (h : H ∈ P) (hx : x ∈ H) : #(pencil L x H) = q+1 := by
  have e := D.replicate (D.flat h) hx
  rw [D.plen h] at e
  have hp := D.hq
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q by omega)
  unfold R at e
  nlinarith

omit [DecidableEq X] in
lemma lineOfFlat (h : Flat L B) (sz : #B = q+1) : B ∈ L := by
  have hp := D.hq
  obtain ⟨a,ha,b,hb,ne⟩ := two (s := B) (by omega)
  obtain ⟨l,hl,u,v⟩ := D.join ne
  have e := eq_of_subset_of_card_le (h hl u v ne ha hb) (by rw [sz,D.len hl])
  exact e ▸ hl

lemma hit (hl : l ∈ L) (h : H ∈ P) (out : ¬ l ⊆ H) : #(H ∩ l) = 1 := by
  obtain ⟨z,hz,zh⟩ := not_subset.mp out
  have u : ∀ k ∈ star L z, #(H ∩ k) ≤ 1 := by
    intro k hk
    obtain ⟨hk,zk⟩ := ms.mp hk
    by_contra! a
    obtain ⟨i,hi,j,hj,ne⟩ := two a
    obtain ⟨b,c⟩ := mem_inter.mp hi
    obtain ⟨d,e⟩ := mem_inter.mp hj
    exact zh (D.flat h hk c e ne b d zk)
  have w : ∀ i ∈ H, #(star (star L z) i) = 1 := by
    intro i hi
    have ne : i ≠ z := by rintro rfl; contradiction
    obtain ⟨k,hk,a,b⟩ := D.join ne
    apply one (x := k) (ms.mpr ⟨ms.mpr ⟨hk,b⟩,a⟩)
    intro m hm
    obtain ⟨hm,im⟩ := ms.mp hm
    obtain ⟨hm,zm⟩ := ms.mp hm
    exact D.uniq hm hk im zm a b ne
  have eq := inc (star L z) H
  rw [sum_congr rfl w] at eq
  have mem : l ∈ star L z := ms.mpr ⟨hl,hz⟩
  by_contra hh
  have t : ∑ k ∈ star L z, #(H ∩ k) < ∑ _k ∈ star L z, (1:ℕ) :=
    sum_lt_sum u ⟨l,mem,lt_of_le_of_ne (u l mem) hh⟩
  rw [eq] at t
  simp [D.plen h,D.rays] at t

lemma meet (a : H ∈ P) (b : K ∈ P) (ne : H ≠ K) : H ∩ K ∈ L := by
  have ns : ¬ K ⊆ H := fun sub => ne (eq_of_subset_of_card_le sub
    (by rw [D.plen a,D.plen b])).symm
  obtain ⟨z,hz,zh⟩ := not_subset.mp ns
  apply D.lineOfFlat
  · intro l hl i j ui uj ij vi vj t ht
    obtain ⟨hi,ki⟩ := mem_inter.mp vi
    obtain ⟨hj,kj⟩ := mem_inter.mp vj
    exact mem_inter.mpr ⟨D.flat a hl ui uj ij hi hj ht,D.flat b hl ui uj ij ki kj ht⟩
  have e := inc (pencil L z K) (H ∩ K)
  have u : ∀ l ∈ pencil L z K, #(H ∩ K ∩ l) = 1 := by
    intro l hl
    obtain ⟨⟨hl,zl⟩,sub⟩ := mp.mp hl
    rw [inter_assoc, inter_eq_right.mpr sub]
    exact D.hit hl a (fun t => zh (t zl))
  have v : ∀ i ∈ H ∩ K, #(star (pencil L z K) i) = 1 := by
    intro i hi
    obtain ⟨hi,ki⟩ := mem_inter.mp hi
    exact D.through (D.flat b) hz ki (by rintro rfl; contradiction)
  rw [sum_congr rfl u,sum_congr rfl v] at e
  simpa [D.pencilCount b hz] using e.symm

lemma lineCap (hl : l ∈ L) : #(blocksOn P l) ≤ q+1 := by
  have hp := D.hq
  have e := inc (blocksOn P l) (univ \ l)
  have a : ∀ A ∈ blocksOn P l, #((univ \ l) ∩ A) = q^2 := by
    intro A hA
    obtain ⟨hA,sub⟩ := mo.mp hA
    have he : (univ \ l) ∩ A = A \ l := by ext; simp [and_comm]
    rw [he, card_sdiff_of_subset sub,D.plen hA,D.len hl]
    unfold R
    omega
  have b : ∀ z ∈ univ \ l, #(star (blocksOn P l) z) ≤ 1 := by
    intro z hz
    by_contra! bad
    obtain ⟨A,u,C,v,ne⟩ := two bad
    simp only [ms,mo] at u v
    have eq : l = A ∩ C := eq_of_subset_of_card_le (subset_inter u.1.2 v.1.2)
      (by rw [D.len (D.meet u.1.1 v.1.1 ne),D.len hl])
    exact (mem_sdiff.mp hz).2 (eq.symm ▸ mem_inter.mpr ⟨u.2,v.2⟩)
  have h := total_bound b
  rw [← e, sum_congr rfl a, sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset
    (subset_univ l), card_univ,D.size,D.len hl] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^2 by positivity)
  unfold V at h
  rw [show q^3+q^2+q+1-(q+1) = q^3+q^2 by omega] at h
  nlinarith

lemma pointCap (x : X) : #(star P x) ≤ R q := by
  have e := inc (star P x) (univ.erase x)
  have a : ∀ A ∈ star P x, #(univ.erase x ∩ A) = q^2+q := by
    intro A hA
    obtain ⟨hA,xa⟩ := ms.mp hA
    have he : univ.erase x ∩ A = A.erase x := by ext; simp
    rw [he,card_erase_of_mem xa,D.plen hA]
    unfold R
    omega
  have b : ∀ z ∈ univ.erase x, #(star (star P x) z) ≤ q+1 := by
    intro z hz
    have ne := (mem_erase.mp hz).1
    obtain ⟨l,hl,u,v⟩ := D.join ne
    refine le_trans ?_ (D.lineCap hl)
    apply card_le_card
    intro A hA
    simp only [ms] at hA
    exact mo.mpr ⟨hA.1.1,D.flat hA.1.1 hl u v ne hA.2 hA.1.2⟩
  have h := total_bound b
  rw [← e,sum_congr rfl a,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,D.size] at h
  have hp := D.hq
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^2+q by positivity)
  unfold R V at *
  rw [show q^3+q^2+q+1-1=q^3+q^2+q by omega] at h
  nlinarith

lemma lineSum (hl : l ∈ L) :
    ∑ y ∈ l, #(star P y) = #P + q * #(blocksOn P l) := by
  rw [← inc]
  have a : ∀ A ∈ P, #(l ∩ A) = 1 + q * (if l ⊆ A then 1 else 0) := by
    intro A hA
    split
    next hh => rw [inter_eq_left.mpr hh,D.len hl]; omega
    next hh => rw [inter_comm,D.hit hl hA hh]; simp
  rw [sum_congr rfl a, sum_add_distrib, ← mul_sum]
  simp only [blocksOn,card_filter,sum_const,smul_eq_mul,mul_one]

lemma avoid (hp : R q < #P) (x : X) : ∃ H ∈ P, x ∉ H := by
  by_contra! bad
  have eq : P = star P x := by ext A; simp; exact bad A
  exact hp.not_ge (eq.symm ▸ D.pointCap x : #P ≤ R q)

/-- A point outside a plane gives a projection onto it. -/
lemma chart (h : H ∈ P) (out : x ∉ H) :
    ∃ f : X → X, ∀ y, y ≠ x → f y ∈ H ∧
      ∀ l ∈ L, x ∈ l → y ∈ l → f y ∈ l := by
  have t : ∀ y : X, ∃ p : X, y ≠ x → p ∈ H ∧
      ∀ l ∈ L, x ∈ l → y ∈ l → p ∈ l := by
    intro y
    by_cases ne : y = x
    · exact ⟨x, fun b => False.elim (b ne)⟩
    obtain ⟨l,hl,yl,xl⟩ := D.join ne
    obtain ⟨p,e⟩ := card_eq_one.mp (D.hit hl h (fun s => out (s xl)))
    have u := mem_inter.mp (show p ∈ H ∩ l by rw [e]; simp)
    refine ⟨p,fun _ => ⟨u.1,?_⟩⟩
    intro k hk a b
    rw [D.uniq hk hl b a yl xl ne]
    exact u.2
  exact Classical.axiomOfChoice t

def traces (P : Fam X) (x : X) (H : Finset X) :=
  (star P x).image (fun A => H ∩ A)
lemma chord (h : H ∈ P) (out : x ∉ H) (a : K ∈ star P x) : H ∩ K ∈ L := by
  obtain ⟨u,v⟩ := ms.mp a
  exact D.meet h u (by rintro rfl; contradiction)

lemma traceInj (h : H ∈ P) (out : x ∉ H) :
    Set.InjOn (fun A => H ∩ A) ↑(star P x) := by
  intro A ha C hc eq
  change H ∩ A = H ∩ C at eq
  by_contra ne
  have j := D.chord h out ha
  have b := D.meet (ms.mp ha).1 (ms.mp hc).1 ne
  have sub : H ∩ A ⊆ A ∩ C := by
    intro z hz
    exact mem_inter.mpr ⟨(mem_inter.mp hz).2,(mem_inter.mp (eq ▸ hz : z ∈ H ∩ C)).2⟩
  have e := eq_of_subset_of_card_le sub (by rw [D.len j,D.len b])
  have u : x ∈ A ∩ C := mem_inter.mpr ⟨(ms.mp ha).2,(ms.mp hc).2⟩
  rw [← e] at u
  exact out (mem_inter.mp u).1

lemma trCount (h : H ∈ P) (out : x ∉ H) :
    #(traces P x H) = #(star P x) := card_image_of_injOn (D.traceInj h out)

lemma trDeg (h : H ∈ P) (out : x ∉ H) (hy : y ∈ H) (hl : l ∈ L)
    (a : x ∈ l) (b : y ∈ l) :
    #(star (traces P x H) y) = #(blocksOn P l) := by
  have e : star (traces P x H) y = (blocksOn P l).image (fun A => H ∩ A) := by
    ext k
    constructor
    · intro hk
      obtain ⟨hk,u⟩ := ms.mp hk
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
      obtain ⟨hA,xA⟩ := ms.mp hA
      exact mem_image.mpr ⟨A,mo.mpr ⟨hA,D.flat hA hl a b
        (by rintro rfl; contradiction) xA (mem_inter.mp u).2⟩,rfl⟩
    · intro hk
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
      obtain ⟨hA,sub⟩ := mo.mp hA
      exact ms.mpr ⟨mem_image.mpr ⟨A,ms.mpr ⟨hA,sub a⟩,rfl⟩,mem_inter.mpr ⟨hy,sub b⟩⟩
  rw [e]
  apply card_image_of_injOn
  apply (D.traceInj h out).mono
  intro A hA
  exact ms.mpr ⟨(mo.mp hA).1,(mo.mp hA).2 a⟩

lemma trSub (h : H ∈ P) (out : x ∉ H) {k : Finset X}
    (hk : k ∈ traces P x H) : k ∈ L ∧ k ⊆ H := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
  exact ⟨D.chord h out hA,inter_subset_left⟩

lemma trHits (h : H ∈ P) (out : x ∉ H) (hl : l ∈ L)
    (sub : l ⊆ H) (miss : l ∉ traces P x H) :
    ∀ k ∈ traces P x H, #(l ∩ k) = 1 := by
  intro k hk
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
  rw [← inter_assoc,inter_eq_left.mpr sub,inter_comm]
  apply D.hit hl (ms.mp hA).1
  intro t
  have e : l = H ∩ A := eq_of_subset_of_card_le (subset_inter sub t)
    (by rw [D.len (D.chord h out hA),D.len hl])
  exact miss (mem_image.mpr ⟨A,hA,e.symm⟩)

omit D [Fintype X] in
lemma transversalSum {G : Fam X} (hit : ∀ k ∈ G, #(B ∩ k) = 1) :
    ∑ y ∈ B, #(star G y) = #G := by
  rw [← inc,sum_congr rfl hit]
  simp

/-- The preimage of a missing line cannot be a plane. A line witnessing the
    failure of closure projects to a second transversal. -/
lemma witness (h : H ∈ P) (out : x ∉ H) (hl : l ∈ L)
    (sub : l ⊆ H) (miss : l ∉ traces P x H) :
    ∃ T : Finset X, T ⊆ H ∧ #T = q+1 ∧ T ∉ L ∧ 2 ≤ #(l ∩ T) ∧
      ∀ k ∈ traces P x H, #(T ∩ k) = 1 := by
  have hp := D.hq
  obtain ⟨f,hf⟩ := D.chart h out
  let S := insert x (univ.filter fun y => f y ∈ l)
  have xs : x ∈ S := mem_insert_self _ _
  have fs : ∀ y, y ≠ x → (y ∈ S ↔ f y ∈ l) := by
    intro y ne
    simp [S,ne]
  have fixedP : ∀ y ∈ H, f y = y := by
    intro y hy
    have ne : y ≠ x := by rintro rfl; contradiction
    obtain ⟨k,hk,a,b⟩ := D.join ne
    obtain ⟨u,v⟩ := hf y ne
    by_contra e
    exact out (D.flat h hk (v k hk b a) a e u hy b)
  have ls : l ⊆ S := by
    intro y hy
    have z := sub hy
    exact (fs y (by rintro rfl; contradiction)).mpr ((fixedP y z).symm ▸ hy)
  have notflat : ¬ Flat L S := by
    intro cl
    have eq := inc (pencil L x S) l
    have a : ∀ k ∈ pencil L x S, #(l ∩ k) = 1 := by
      intro k hk
      obtain ⟨⟨hk,xk⟩,ks⟩ := mp.mp hk
      have sz := D.len hk
      have yy : ∃ y ∈ k, y ≠ x := by
        by_contra! bad
        have := one xk bad
        omega
      obtain ⟨y,hy⟩ := yy
      have v := (hf y hy.2).2 k hk xk hy.1
      have b := (fs y hy.2).mp (ks hy.1)
      apply one (x := f y) (mem_inter.mpr ⟨b,v⟩)
      intro z hz
      obtain ⟨u,w⟩ := mem_inter.mp hz
      by_contra ne
      exact out (D.flat h hk w v ne (sub u) (sub b) xk)
    have b : ∀ y ∈ l, #(star (pencil L x S) y) = 1 := by
      intro y hy
      exact D.through cl xs (ls hy) (by rintro rfl; exact out (sub hy))
    rw [sum_congr rfl a,sum_congr rfl b] at eq
    simp only [sum_const,smul_eq_mul,mul_one] at eq
    have sz := D.replicate cl xs
    rw [eq,D.len hl] at sz
    have sp : S ∈ P := (D.planes S).mpr ⟨by unfold R; nlinarith,cl⟩
    have sa := ms.mpr (show S ∈ P ∧ x ∈ S from ⟨sp,xs⟩)
    have e := eq_of_subset_of_card_le (subset_inter sub ls)
      (by rw [D.len (D.chord h out sa),D.len hl])
    exact miss (mem_image.mpr ⟨S,sa,e.symm⟩)
  have nf : ∃ j ∈ L, ∃ a b, a ∈ j ∧ b ∈ j ∧ a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ ¬ j ⊆ S := by
    by_contra no
    apply notflat
    intro j hj a b ha hb e u v
    by_contra bad
    exact no ⟨j,hj,a,b,ha,hb,e,u,v,bad⟩

  obtain ⟨j,hj,a,b,aj,bj,ne,as',bs',bad⟩ := nf
  have xj : x ∉ j := by
    intro u
    have v : ∃ z ∈ j, z ∈ S ∧ z ≠ x := by
      by_cases ax : a = x
      · exact ⟨b,bj,bs',fun eq => ne (ax.trans eq.symm)⟩
      · exact ⟨a,aj,as',ax⟩
    obtain ⟨z,zj,zs,zx⟩ := v
    have fz := (fs z zx).mp zs
    have fzj := (hf z zx).2 j hj u zj
    apply bad
    intro w wj
    by_cases wx : w = x
    · exact wx.symm ▸ xs
    apply (fs w wx).mpr
    have fw := hf w wx
    have e : f w = f z := by
      by_contra n
      exact out (D.flat h hj (fw.2 j hj u wj) fzj n fw.1 (sub fz) u)
    rwa [e]
  have nx : ∀ z ∈ j, z ≠ x := by intro z hz; rintro rfl; contradiction
  have inj : Set.InjOn f ↑j := by
    intro u hu v hv e
    obtain ⟨ku,hku,xu,uu⟩ := D.join (nx u hu).symm
    obtain ⟨kv,hkv,xv,vv⟩ := D.join (nx v hv).symm
    have fu := hf u (nx u hu)
    have fv := hf v (nx v hv)
    have un : f u ≠ x := by intro t; exact out (t ▸ fu.1)
    have same := D.uniq hku hkv xu (fu.2 ku hku xu uu) xv
      (e.symm ▸ fv.2 kv hkv xv vv) un.symm
    by_contra n
    have eq := D.uniq hj hku hu hv uu (same.symm ▸ vv) n
    exact xj (eq.symm ▸ xu)
  let T := j.image f
  have fa : f a ∈ l ∩ T := mem_inter.mpr ⟨(fs a (nx a aj)).mp as',mem_image_of_mem _ aj⟩
  have fb : f b ∈ l ∩ T := mem_inter.mpr ⟨(fs b (nx b bj)).mp bs',mem_image_of_mem _ bj⟩
  have fn : f a ≠ f b := fun t => ne (inj aj bj t)
  have subT : T ⊆ H := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact (hf z (nx z hz)).1
  have nt : T ∉ L := by
    intro ht
    have e := D.uniq ht hl (mem_inter.mp fa).2 (mem_inter.mp fb).2
      (mem_inter.mp fa).1 (mem_inter.mp fb).1 fn
    apply bad
    intro z hz
    exact (fs z (nx z hz)).mpr (e ▸ (show f z ∈ T from mem_image_of_mem _ hz))
  refine ⟨T,subT,(card_image_of_injOn inj).trans (D.len hj),nt,
    one_lt_card.mpr ⟨_,fa,_,fb,fn⟩,?_⟩
  intro k hk
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
  have chordA := D.chord h out hA
  obtain ⟨hA,xa⟩ := ms.mp hA
  have iffA : ∀ z ∈ j, f z ∈ H ∩ A ↔ z ∈ A := by
    intro z hz
    obtain ⟨u,hu,xu,zu⟩ := D.join (nx z hz).symm
    have fz := hf z (nx z hz)
    have fzu := fz.2 u hu xu zu
    constructor
    · intro t
      exact D.flat hA hu xu fzu (fun e => out (e.symm ▸ fz.1)) xa (mem_inter.mp t).2 zu
    intro t
    exact mem_inter.mpr ⟨fz.1,D.flat hA hu xu zu (nx z hz).symm xa t fzu⟩
  have ns : ¬ j ⊆ A := by
    intro s
    have sub' : T ⊆ H ∩ A := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (iffA w hw).mpr (s hw)
    have eq := eq_of_subset_of_card_le sub' (by
      rw [D.len chordA,show #T = q+1 from (card_image_of_injOn inj).trans (D.len hj)])
    exact nt (eq.symm ▸ chordA)
  obtain ⟨z,e⟩ := card_eq_one.mp (D.hit hj hA ns)
  have az := mem_inter.mp (show z ∈ A ∩ j by rw [e]; simp)
  apply one (x := f z) (mem_inter.mpr ⟨mem_image_of_mem _ az.2,(iffA z az.2).mpr az.1⟩)
  intro u hu
  obtain ⟨ut,ua⟩ := mem_inter.mp hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ut
  have t : w ∈ A ∩ j := mem_inter.mpr ⟨(iffA w hw).mp ua,hw⟩
  rw [e] at t
  rw [mem_singleton.mp t]

variable {T : Finset X} {G : Fam X}

lemma strange (ht : T ∉ L) (sz : #T = q+1) (hl : l ∈ L) : #(l ∩ T) ≤ q := by
  by_contra! gt
  have e := eq_of_subset_of_card_le (inter_subset_right : l ∩ T ⊆ T) (by omega)
  have s : T ⊆ l := by exact fun z hz => (mem_inter.mp (show z ∈ l ∩ T by rw [e]; exact hz)).1
  exact ht ((eq_of_subset_of_card_le s (by rw [sz,D.len hl])).symm ▸ hl)

lemma bounds (h : H ∈ P) (inside : ∀ k ∈ G, k ∈ L ∧ k ⊆ H)
    (hits : ∀ k ∈ G, #(T ∩ k) = 1)
    (st : T ⊆ H) (sz : #T = q+1) (ht : T ∉ L)
    (hl : l ∈ L) (sl : l ⊆ H) (lo : 2 ≤ #(l ∩ T)) :
    (∀ y ∈ l ∩ T, #(star G y)+2 ≤ q+1) ∧
    (∀ y ∈ l \ T, #(star G y) ≤ #(T \ l)) := by
  have miss : l ∉ G := by intro a; rw [inter_comm,hits l a] at lo; omega
  constructor
  · intro y hy
    obtain ⟨yl,yt⟩ := mem_inter.mp hy
    have a : ¬ T ⊆ l := by
      intro sub
      exact ht ((eq_of_subset_of_card_le sub (by rw [sz,D.len hl])).symm ▸ hl)
    obtain ⟨z,zt,zl⟩ := not_subset.mp a
    have ne : y ≠ z := by rintro rfl; contradiction
    obtain ⟨m,hm,u,v⟩ := D.join ne
    have ms' : m ⊆ H := D.flat h hm u v ne (sl yl) (st zt)
    have miss' : m ∉ G := by
      intro t
      have b : 1 < #(T ∩ m) :=
        one_lt_card.mpr ⟨y,mem_inter.mpr ⟨yt,u⟩,z,mem_inter.mpr ⟨zt,v⟩,ne⟩
      rw [hits m t] at b
      omega
    have sub : insert m (insert l (star G y)) ⊆ pencil L y H := by
      apply insert_subset (mp.mpr ⟨⟨hm,u⟩,ms'⟩)
      apply insert_subset (mp.mpr ⟨⟨hl,yl⟩,sl⟩)
      intro k hk
      obtain ⟨a,b⟩ := ms.mp hk
      exact mp.mpr ⟨⟨(inside k a).1,b⟩,(inside k a).2⟩
    have t := card_le_card sub
    have ml : m ≠ l := by rintro rfl; contradiction
    rw [card_insert_of_notMem (by simp [ml,miss']),card_insert_of_notMem
      (by simp [miss]),D.pencilCount h (sl yl)] at t
    omega
  intro y hy
  obtain ⟨yl,yt⟩ := mem_sdiff.mp hy
  have u : ∀ k ∈ star G y, #((T \ l) ∩ k) = 1 := by
    intro k hk
    obtain ⟨kg,yk⟩ := ms.mp hk
    have eq : (T \ l) ∩ k = T ∩ k := by
      apply Subset.antisymm
      · intro z hz
        obtain ⟨a,b⟩ := mem_inter.mp hz
        exact mem_inter.mpr ⟨(mem_sdiff.mp a).1,b⟩
      intro z hz
      obtain ⟨a,b⟩ := mem_inter.mp hz
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨a,?_⟩,b⟩
      intro zl
      have ne : y ≠ z := by rintro rfl; contradiction
      have e := D.uniq (inside k kg).1 hl yk b yl zl ne
      exact miss (e ▸ kg)
    rw [eq,hits k kg]
  have a := transversalSum u
  have b : ∀ z ∈ T \ l, #(star (star G y) z) ≤ 1 := by
    intro z hz
    have n : y ≠ z := by rintro rfl; exact yt (mem_sdiff.mp hz).1
    by_contra! bad
    obtain ⟨j,hj,k,hk,ne⟩ := two bad
    simp only [ms] at hj hk
    exact ne (D.uniq (inside j hj.1.1).1 (inside k hk.1.1).1 hj.1.2 hj.2 hk.1.2 hk.2 n)
  simpa only [a,mul_one] using total_bound b

omit D in
lemma calcBound {a b n : ℕ} (w : 3 ≤ a) (v : a ≤ n) (sd : b + a = n+1) :
    b*b + a*(n-1) + 2*n ≤ R n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le w
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
  have e : b = j+1 := by omega
  rw [e,show 3+i+j-1=2+i+j by omega]
  unfold R
  nlinarith [Nat.zero_le (i*j)]

lemma localGap (h : H ∈ P) (out : x ∉ H) (hl : l ∈ L)
    (sl : l ⊆ H) (miss : l ∉ traces P x H) :
    #(star P x) + 2*q ≤ R q ∧
    ∀ y ∈ l, #(star (traces P x H) y) + 2 ≤ q+1 := by
  let A := traces P x H
  have inside : ∀ k ∈ A, k ∈ L ∧ k ⊆ H := fun _ a => D.trSub h out a
  obtain ⟨T,st,sz,ht,lo,hits⟩ := D.witness h out hl sl miss
  have subcard : ∀ b : Finset X, #(T \ b) + #(b ∩ T) = q+1 := by
    intro b
    rw [inter_comm,card_sdiff_add_card_inter,sz]
  have hp := D.hq
  constructor
  · rw [← D.trCount h out]
    change #A + 2*q ≤ R q
    by_cases big : ∃ b ∈ L, b ⊆ H ∧ 3 ≤ #(b ∩ T)
    · obtain ⟨b,hb,sb,w⟩ := big
      have v := D.strange ht sz hb
      obtain ⟨u,t⟩ := D.bounds h inside hits st sz ht hb sb (by omega)
      have mb : b ∉ A := by intro a; rw [inter_comm,hits b a] at w; omega
      have sm : ∑ y ∈ b, #(star A y) = #A := transversalSum (D.trHits h out hb sb mb)
      have a := total_bound (f := fun y => #(star A y)) (n := q-1)
        (s := b ∩ T) (fun y hy => by have := u y hy; omega)
      have c := total_bound t
      have sc : #(b \ T) + #(b ∩ T) = q+1 := by rw [card_sdiff_add_card_inter,D.len hb]
      have sd := subcard b
      have e : ∑ y ∈ b \ T, #(star A y) + ∑ y ∈ b ∩ T, #(star A y) = #A := by
        have dj : Disjoint (b \ T) (b ∩ T) := Finset.disjoint_left.mpr
          (fun z hz wt => (mem_sdiff.mp hz).2 (mem_inter.mp wt).2)
        have eqU : (b \ T) ∪ (b ∩ T) = b := by
          ext z
          simp only [mem_union,mem_sdiff,mem_inter]
          tauto
        rw [← sm, ← sum_union dj, eqU]
      have e1 : #(b \ T) = #(T \ b) := by omega
      rw [e1] at c
      have z := calcBound w v sd
      change ∑ y ∈ b \ T, #(star A y) ≤ #(T \ b) * #(T \ b) at c
      omega
    · have u : ∀ y ∈ T, #(star A y) ≤ 1 := by
        intro y hy
        let F := pencil L y H
        have v : star A y ⊆ F := by
          intro k hk
          obtain ⟨kg,yk⟩ := ms.mp hk
          exact mp.mpr ⟨⟨(inside k kg).1,yk⟩,(inside k kg).2⟩
        have a : ∀ k ∈ F, #((T.erase y) ∩ k) ≤ 1 := by
          intro k hk
          obtain ⟨⟨kl,yk⟩,ks⟩ := mp.mp hk
          have s : #(k ∩ T) < 3 := by
            by_contra! ge
            exact big ⟨k,kl,ks,ge⟩
          have eq : T.erase y ∩ k = (k ∩ T).erase y := by ext; simp only [mem_erase, mem_inter]; tauto
          rw [eq,card_erase_of_mem (mem_inter.mpr ⟨yk,hy⟩)]
          omega
        have z : ∀ k ∈ star A y, #((T.erase y) ∩ k) = 0 := by
          intro k hk
          obtain ⟨kg,yk⟩ := ms.mp hk
          have eq : T.erase y ∩ k = (T ∩ k).erase y := by ext; simp only [mem_erase, mem_inter]; tauto
          rw [eq,card_erase_of_mem (mem_inter.mpr ⟨hy,yk⟩),hits k kg]
        have z' : ∀ t ∈ T.erase y, #(star F t) = 1 := by
          intro t ht'
          exact D.through (D.flat h) (st hy) (st (mem_erase.mp ht').2) (mem_erase.mp ht').1
        have eq := inc F (T.erase y)
        rw [sum_congr rfl z',← sum_sdiff v, sum_congr rfl z] at eq
        have b := total_bound (s := F \ star A y) (n := 1)
          (f := fun k => #(T.erase y ∩ k)) (fun k hk => a k (mem_sdiff.mp hk).1)
        simp only [sum_const,smul_eq_mul,mul_zero,mul_one,add_zero,card_erase_of_mem hy,sz] at eq
        have fc : #F = q+1 := D.pencilCount h (st hy)
        rw [mul_one,card_sdiff_of_subset v,fc] at b
        omega
      have e := total_bound u
      rw [transversalSum hits,sz,mul_one] at e
      unfold R
      nlinarith
  intro y hy
  obtain ⟨u,t⟩ := D.bounds h inside hits st sz ht hl sl lo
  by_cases mem : y ∈ T
  · exact u y (mem_inter.mpr ⟨hy,mem⟩)
  have t1 := t y (mem_sdiff.mpr ⟨hy,mem⟩)
  have t2 := subcard l
  change #(star A y) + 2 ≤ q+1
  omega

lemma gapAt (hp : R q < #P) (hl : l ∈ L) (small : #(blocksOn P l) < q+1)
    (top : ∀ j ∈ L, #(blocksOn P j) < q+1 → #(blocksOn P j) ≤ #(blocksOn P l)) (a : x ∈ l) :
    #(star P x) + 2*q ≤ R q ∧ #(star P x) ≤ (q+1)*#(blocksOn P l) ∧ #(blocksOn P l) < q := by
  obtain ⟨H,h,out⟩ := D.avoid hp x
  obtain ⟨y,e⟩ := card_eq_one.mp (D.hit hl h (fun s => out (s a)))
  obtain ⟨yh,yl⟩ := mem_inter.mp (show y ∈ H ∩ l by rw [e]; simp)
  have deg := D.trDeg h out yh hl a yl
  have ns : ¬ pencil L y H ⊆ star (traces P x H) y := by
    intro sub
    have c := card_le_card sub
    rw [D.pencilCount h yh,deg] at c
    omega
  obtain ⟨b,hb,u⟩ := not_subset.mp ns
  obtain ⟨⟨bl,yb⟩,bs⟩ := mp.mp hb
  have mb : b ∉ traces P x H := fun v => u (ms.mpr ⟨v,yb⟩)
  obtain ⟨gap,bd⟩ := D.localGap h out bl bs mb
  have ybd := bd y yb
  rw [deg] at ybd
  have cap : ∀ z ∈ b, #(star (traces P x H) z) ≤ #(blocksOn P l) := by
    intro z zb
    have zh := bs zb
    have ne : x ≠ z := by rintro rfl; contradiction
    obtain ⟨j,hj,xj,zj⟩ := D.join ne
    have t := bd z zb
    rw [D.trDeg h out zh hj xj zj] at t ⊢
    exact top j hj (by omega)
  have v := total_bound cap
  rw [transversalSum (D.trHits h out bl bs mb), D.trCount h out, D.len bl] at v
  exact ⟨gap,v,by omega⟩

lemma full (all : ∀ l ∈ L, #(blocksOn P l) = q+1) (x : X) : #(star P x) = R q := by
  have e := inc (star P x) (univ.erase x)
  have a : ∀ A ∈ star P x, #(univ.erase x ∩ A) = q^2+q := by
    intro A hA
    obtain ⟨hA,xa⟩ := ms.mp hA
    have he : univ.erase x ∩ A = A.erase x := by ext; simp
    rw [he,card_erase_of_mem xa,D.plen hA]
    unfold R
    omega
  have b : ∀ z ∈ univ.erase x, #(star (star P x) z) = q+1 := by
    intro z hz
    have ne := (mem_erase.mp hz).1
    obtain ⟨l,hl,u,v⟩ := D.join ne
    have eq : star (star P x) z = blocksOn P l := by
      ext A
      simp only [ms,mo]
      exact ⟨fun t => ⟨t.1.1,D.flat t.1.1 hl u v ne t.2 t.1.2⟩,
        fun t => ⟨⟨t.1,t.2 v⟩,t.2 u⟩⟩
    rw [eq, all l hl]
  rw [sum_congr rfl a,sum_congr rfl b,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,D.size] at e
  have hp := D.hq
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q^2+q by positivity)
  unfold V at e
  unfold R
  rw [show q^3+q^2+q+1-1=q^3+q^2+q by omega] at e
  nlinarith

/-- No numerical or geometric hypotheses beyond the design parameters
    and the definition of its family of planes. -/
theorem gap : #P = V q ∨ #P + 2*q^2 ≤ V q := by
  have hq := D.hq
  by_cases hp : R q < #P
  · let F := L.filter fun l => #(blocksOn P l) < q+1
    by_cases ex : F.Nonempty
    · right
      obtain ⟨l,hl,best⟩ := exists_max_image F (fun j => #(blocksOn P j)) ex
      obtain ⟨hl,small⟩ := mem_filter.mp hl
      have local' := fun x (a : x ∈ l) => D.gapAt hp hl small
        (fun j hj t => best j (mem_filter.mpr ⟨hj,t⟩)) a
      have sz := D.len hl
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #l by omega)
      have k := (local' x hx).2.2
      by_cases near : #(blocksOn P l)+1 = q
      · have g : ∀ z ∈ l, #(star P z) ≤ R q - 2*q :=
          fun z hz => by have := (local' z hz).1; omega
        have e := total_bound g
        rw [D.lineSum hl,sz] at e
        have t : R q - 2*q + 2*q = R q := Nat.sub_add_cancel (by unfold R; nlinarith)
        have u := congrArg (fun n : ℕ => (q+1)*n) t
        have v := congrArg (fun n : ℕ => q*n) near
        unfold R V at *
        nlinarith
      have g := total_bound (s := l) (f := fun z => #(star P z))
        (n := (q+1)*#(blocksOn P l)) (fun z hz => (local' z hz).2.1)
      rw [D.lineSum hl,sz] at g
      have t := Nat.mul_le_mul_left (R q) (show #(blocksOn P l)+2 ≤ q by omega)
      unfold V R at *
      nlinarith
    left
    have all : ∀ l ∈ L, #(blocksOn P l) = q+1 := by
      intro l hl
      apply le_antisymm (D.lineCap hl)
      by_contra! bad
      exact ex ⟨l,mem_filter.mpr ⟨hl,bad⟩⟩
    have e := inc P univ
    have a : ∀ H ∈ P, #(univ ∩ H) = R q := fun H hH => by simp [D.plen hH]
    have b : ∀ x ∈ (univ : Finset X), #(star P x) = R q := fun x _ => D.full all x
    rw [sum_congr rfl a,sum_congr rfl b,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      card_univ,D.size] at e
    exact Nat.eq_of_mul_eq_mul_right (show 0 < R q by unfold R; omega) e
  right
  have pp := not_lt.mp hp
  unfold R at pp
  unfold V
  nlinarith [Nat.mul_le_mul_left (q^2) hq]

theorem nonfull (ne : #P ≠ V q) : #P ≤ q^3 - q^2 + q + 1 := by
  have a := D.gap.resolve_left ne
  have b := Nat.mul_le_mul_left (q^2) D.hq
  have c : q^2 ≤ q^3 := by nlinarith
  unfold V at a
  omega

omit D in
theorem seven {L' P' : Fam X} (E : Design 7 L' P') :
    #P' = 400 ∨ #P' ≤ 302 := by
  have := E.gap
  unfold V at this
  omega

end Design
end PlaneGap
#eval Lean.versionString
#print axioms PlaneGap.Design.witness
#print axioms PlaneGap.Design.localGap
#print axioms PlaneGap.Design.gap
#print axioms PlaneGap.Design.nonfull
#print axioms PlaneGap.Design.seven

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
end

/- Part III. All arguments below use finite incidence only. -/
open Finset PlaneGap
noncomputable section
namespace HyperGap
set_option maxHeartbeats 1200000
variable {X : Type} [DecidableEq X]

def vol (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => vol q n * q + 1

variable {q n : ℕ} {L : Fam X} {U H K C B l j : Finset X} {x y z : X}

lemma vstep (q n : ℕ) : vol q (n+1) = vol q n * q + 1 := rfl
lemma vdiff (q n : ℕ) : vol q (n+1) = vol q n + q^(n+1) := by
  induction n with
  | zero => simp [vol,add_comm]
  | succ n ih =>
    rw [vstep q (n+1),ih,pow_succ q (n+1)]
    have e := vstep q n
    nlinarith

lemma vp (q n : ℕ) : 0 < vol q n := by cases n <;> simp [vol]

structure Net (q : ℕ) (L : Fam X) : Prop where
  hq : 2 ≤ q
  len : ∀ ⦃l⦄, l ∈ L → #l = q+1
  join : ∀ ⦃a b : X⦄, a ≠ b → ∃ l ∈ L, a ∈ l ∧ b ∈ l
  uniq : ∀ ⦃l m⦄, l ∈ L → m ∈ L → ∀ ⦃a b : X⦄,
    a ∈ l → b ∈ l → a ∈ m → b ∈ m → a ≠ b → l = m

def Space (q n : ℕ) (L : Fam X) (U : Finset X) : Prop := #U = vol q n ∧ Flat L U
def sect (q n : ℕ) (L : Fam X) (U : Finset X) : Fam X :=
  haveI := Classical.propDecidable
  U.powerset.filter (Space q n L)
omit [DecidableEq X] in
@[simp] lemma sc : H ∈ sect q n L U ↔ H ⊆ U ∧ Space q n L H := by
  simp [sect]
omit [DecidableEq X] in
lemma inside (a : H ∈ sect q n L U) : H ⊆ U := (sc.mp a).1
omit [DecidableEq X] in
lemma dim (a : H ∈ sect q n L U) : Space q n L H := (sc.mp a).2

lemma exactSum {α : Type} {S : Finset α} {f : α → ℕ} {k : ℕ}
    (b : ∀ i ∈ S, f i ≤ k) (e : ∑ i ∈ S, f i = #S * k) :
    ∀ i ∈ S, f i = k := by
  intro i h
  by_contra no
  have t : ∑ j ∈ S, f j < ∑ _j ∈ S, k :=
    sum_lt_sum b ⟨i,h,lt_of_le_of_ne (b i h) no⟩
  rw [sum_const,smul_eq_mul,e] at t
  exact lt_irrefl _ t

namespace Net
variable (D : Net q L)
include D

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


lemma hit (u : Space q (n+1) L U) (h : H ∈ sect q n L U) (hl : l ∈ L)
    (lu : l ⊆ U) (out : ¬ l ⊆ H) : #(H ∩ l) = 1 := by
  obtain ⟨z,hz,zh⟩ := not_subset.mp out
  have cap : ∀ k ∈ pencil L z U, #(H ∩ k) ≤ 1 := by
    intro k hk
    obtain ⟨⟨hk,zk⟩,_⟩ := mp.mp hk
    by_contra! a
    obtain ⟨i,hi,j,hj,ne⟩ := two a
    obtain ⟨b,c⟩ := mem_inter.mp hi
    obtain ⟨d,e⟩ := mem_inter.mp hj
    exact zh ((dim h).2 hk c e ne b d zk)
  have w : ∀ i ∈ H, #(star (pencil L z U) i) = 1 :=
    fun i hi => D.through u.2 (lu hz) (inside h hi) (by rintro rfl; contradiction)
  have eq := inc (pencil L z U) H
  rw [sum_congr rfl w,sum_const,smul_eq_mul,(dim h).1] at eq
  have sz := D.replicate u.2 (lu hz)
  rw [u.1,vstep] at sz
  have hp := D.hq
  have e := Nat.eq_of_mul_eq_mul_right (show 0 < q by omega) (Nat.add_right_cancel sz)
  apply exactSum cap _ l (mp.mpr ⟨⟨hl,hz⟩,lu⟩)
  rw [eq,e]

lemma meet (a : H ∈ sect q (n+1) L U) (b : K ∈ sect q (n+1) L U)
    (u : Space q (n+2) L U) (ne : H ≠ K) : H ∩ K ∈ sect q n L H := by
  have ns : ¬ K ⊆ H := fun sub => ne (eq_of_subset_of_card_le sub
    (by rw [(dim a).1,(dim b).1])).symm
  obtain ⟨z,hz,zh⟩ := not_subset.mp ns
  refine sc.mpr ⟨inter_subset_left,?_,?_⟩
  · have e := inc (pencil L z K) (H ∩ K)
    have f : ∀ l ∈ pencil L z K, #(H ∩ K ∩ l) = 1 := by
      intro l hl
      obtain ⟨⟨hl,zl⟩,sub⟩ := mp.mp hl
      rw [inter_assoc, inter_eq_right.mpr sub]
      exact D.hit u a hl (Subset.trans sub (inside b)) (fun t => zh (t zl))
    have g : ∀ i ∈ H ∩ K, #(star (pencil L z K) i) = 1 := by
      intro i hi
      obtain ⟨hi,ki⟩ := mem_inter.mp hi
      exact D.through (dim b).2 hz ki (by rintro rfl; contradiction)
    rw [sum_congr rfl f,sum_congr rfl g] at e
    simp only [sum_const,smul_eq_mul,mul_one] at e
    have sz := D.replicate (dim b).2 hz
    rw [e,(dim b).1,vstep] at sz
    have hp := D.hq
    exact Nat.eq_of_mul_eq_mul_right (show 0 < q by omega) (Nat.add_right_cancel sz)
  · intro l hl i k ui uk ik vi vk t ht
    obtain ⟨hi,ki⟩ := mem_inter.mp vi
    obtain ⟨hk,kk⟩ := mem_inter.mp vk
    exact mem_inter.mpr ⟨(dim a).2 hl ui uk ik hi hk ht,(dim b).2 hl ui uk ik ki kk ht⟩

open PlaneGap.Design (traces)
lemma tr (u : Space q (n+2) L U) (h : H ∈ sect q (n+1) L U) (out : x ∉ H)
    {F : Fam X} (sub : F ⊆ sect q (n+1) L U) :
    #(traces F x H) = #(star F x) ∧ traces F x H ⊆ sect q n L H := by
  have aux : ∀ A ∈ star F x, H ∩ A ∈ sect q n L H := by
    intro A ha
    obtain ⟨ha,xa⟩ := ms.mp ha
    exact D.meet h (sub ha) u (by rintro rfl; contradiction)
  constructor
  · apply card_image_of_injOn
    intro A ha C hc eq
    change H ∩ A = H ∩ C at eq
    by_contra ne
    have b := D.meet (sub (ms.mp ha).1) (sub (ms.mp hc).1) u ne
    have s : H ∩ A ⊆ A ∩ C := by
      intro z hz
      exact mem_inter.mpr ⟨(mem_inter.mp hz).2,(mem_inter.mp (eq ▸ hz : z ∈ H ∩ C)).2⟩
    have e := eq_of_subset_of_card_le s (by rw [(dim (aux A ha)).1,(dim b).1])
    have w : x ∈ A ∩ C := mem_inter.mpr ⟨(ms.mp ha).2,(ms.mp hc).2⟩
    rw [← e] at w
    exact out (mem_inter.mp w).1
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    exact aux A hA

lemma extend (u : Space q (n+2) L U) (h : H ∈ sect q (n+1) L U)
    {F G : Fam X} (sub : F ⊆ sect q (n+1) L U) (hf : H ∈ F)
    (g : ∀ A ∈ F, H ≠ A → H ∩ A ∈ G) :
    #F ≤ #G*q+1 := by
  have b : ∀ x ∈ U \ H, #(star (F.erase H) x) ≤ #G := by
    intro x hx
    have e := D.tr u h (mem_sdiff.mp hx).2 (Subset.trans (erase_subset H F) sub)
    rw [← e.1]
    apply card_le_card
    intro T ht
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
    have t := mem_erase.mp (ms.mp hA).1
    exact g A t.2 t.1.symm
  have a : ∀ A ∈ F.erase H, #((U \ H) ∩ A) = q^(n+1) := by
    intro A ha
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    have au := inside (sub ha)
    have e : (U \ H) ∩ A = A \ (H ∩ A) := by
      ext z
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun t => ⟨t.2,fun v => t.1.2 v.1⟩,fun t => ⟨⟨au t.1,fun v => t.2 ⟨v,t.1⟩⟩,t.1⟩⟩
    rw [e,card_sdiff_of_subset inter_subset_right,(dim (sub ha)).1,
      (dim (D.meet h (sub ha) u ne.symm)).1,vdiff]
    omega
  have f := total_bound b
  rw [← inc,sum_congr rfl a,sum_const,smul_eq_mul,card_sdiff_of_subset (inside h),
    u.1,(dim h).1,vdiff q (n+1),Nat.add_sub_cancel_left,pow_succ q (n+1)] at f
  have hp := D.hq
  have le : #(F.erase H) ≤ #G*q := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(n+1) by positivity)
    exact f.trans (le_of_eq (by ring))
  rw [← card_erase_add_one hf]
  omega

lemma grow (u : Space q (n+2) L U) (h : H ∈ sect q (n+1) L U) :
    #(sect q (n+1) L U) ≤ #(sect q n L H)*q+1 :=
  D.extend u h (Subset.refl _) h (fun _ a ne => D.meet h a u ne)

lemma caps (u : Space q (n+1) L U) :
    #(sect q n L U) ≤ vol q (n+1) ∧ ∀ x, #(star (sect q n L U) x) ≤ vol q n := by
  induction n generalizing U with
  | zero =>
    have oneS : ∀ x, #(star (sect q 0 L U) x) ≤ vol q 0 := by
      intro x
      change _ ≤ 1
      rw [card_le_one]
      intro A a B b
      have e : ∀ C ∈ star (sect q 0 L U) x, C = {x} := by
        intro C hc
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (ms.mp hc).2)
          (by rw [(dim (ms.mp hc).1).1,card_singleton]; exact le_rfl)).symm
      exact (e A a).trans (e B b).symm
    refine ⟨?_,oneS⟩
    have e := total_bound (s := U) (fun x _ => oneS x)
    have a : ∀ A ∈ sect q 0 L U, #(U ∩ A) = 1 := by
      intro A ha
      rw [inter_eq_right.mpr (inside ha)]
      exact (dim ha).1
    rw [← inc,sum_congr rfl a,sum_const,smul_eq_mul,mul_one,u.1] at e
    simpa [vol] using e
  | succ n ih =>
    constructor
    · by_cases ex : (sect q (n+1) L U).Nonempty
      · obtain ⟨H,h⟩ := ex
        exact (D.grow u h).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (ih (dim h)).1) 1)
      rw [not_nonempty_iff_eq_empty.mp ex,card_empty]
      omega
    · intro x
      by_cases ex : (star (sect q (n+1) L U) x).Nonempty
      · obtain ⟨H,h⟩ := ex
        obtain ⟨hh,xh⟩ := ms.mp h
        have e := D.extend u hh (G := star (sect q n L H) x) (filter_subset _ _) h
          (fun A a ne => ms.mpr ⟨D.meet hh (ms.mp a).1 u ne,mem_inter.mpr ⟨xh,(ms.mp a).2⟩⟩)
        exact e.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ((ih (dim hh)).2 x)) 1)
      rw [not_nonempty_iff_eq_empty.mp ex,card_empty]
      omega

lemma allPoints (u : Space q (n+1) L U) (full : #(sect q n L U) = vol q (n+1))
    (hx : x ∈ U) : #(star (sect q n L U) x) = vol q n := by
  have a : ∀ A ∈ sect q n L U, #(U ∩ A) = vol q n := by
    intro A ha
    rw [inter_eq_right.mpr (inside ha),(dim ha).1]
  apply exactSum (S := U) (fun i _ => (D.caps u).2 i) _ x hx
  rw [← inc,sum_congr rfl a,sum_const,smul_eq_mul,full,u.1]

lemma down (u : Space q (n+2) L U) (h : H ∈ sect q (n+1) L U)
    (full : #(sect q (n+1) L U) = vol q (n+2)) :
    #(sect q n L H) = vol q (n+1) := by
  have e := D.grow u h
  rw [full,vstep q (n+1)] at e
  have hp := D.hq
  exact le_antisymm (D.caps (dim h)).1
    (Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right e) (by omega))

lemma saturated (u : Space q (n+2) L U) (h : H ∈ sect q (n+1) L U)
    (out : x ∉ H) (p : #(star (sect q (n+1) L U) x) = vol q (n+1)) :
    traces (sect q (n+1) L U) x H = sect q n L H := by
  have t := D.tr u h out (Subset.refl _)
  exact eq_of_subset_of_card_le t.2 (by rw [t.1,p]; exact (D.caps (dim h)).1)

lemma lineSum (u : Space q (n+1) L U) (hl : l ∈ L) (lu : l ⊆ U)
    {F : Fam X} (sub : F ⊆ sect q n L U) :
    ∑ y ∈ l, #(star F y) = #F + q * #(blocksOn F l) := by
  rw [← inc]
  have a : ∀ A ∈ F, #(l ∩ A) = 1 + q * (if l ⊆ A then 1 else 0) := by
    intro A hA
    split
    next hh => rw [inter_eq_left.mpr hh,D.len hl]; omega
    next hh => rw [inter_comm,D.hit u (sub hA) hl lu hh]; simp
  rw [sum_congr rfl a, sum_add_distrib, ← mul_sum]
  simp only [blocksOn,card_filter,sum_const,smul_eq_mul,mul_one]

lemma lineCount (u : Space q (n+2) L U) (full : #(sect q (n+1) L U) = vol q (n+2))
    (hl : l ∈ L) (lu : l ⊆ U) :
    #(blocksOn (sect q (n+1) L U) l) = vol q n := by
  have e := D.lineSum u hl lu (Subset.refl _)
  rw [sum_congr rfl (fun y hy => D.allPoints u full (lu hy)),sum_const,smul_eq_mul,
    D.len hl,full,vstep q (n+1)] at e
  have hp := D.hq
  apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
  linarith [vstep q n]

lemma pair (u : Space q (n+2) L U) (full : #(sect q (n+1) L U) = vol q (n+2))
    (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    #(star (star (sect q (n+1) L U) x) y) = vol q n := by
  obtain ⟨l,hl,a,b⟩ := D.join ne
  have e : star (star (sect q (n+1) L U) x) y = blocksOn (sect q (n+1) L U) l := by
    ext A
    simp only [ms,mo]
    exact ⟨fun t => ⟨t.1.1,(dim t.1.1).2 hl a b ne t.1.2 t.2⟩,
      fun t => ⟨⟨t.1,t.2 a⟩,t.2 b⟩⟩
  rw [e,D.lineCount u full hl (u.2 hl a b ne hx hy)]

lemma flagCount (u : Space q (n+3) L U) (full : #(sect q (n+2) L U) = vol q (n+3))
    (hx : x ∈ U) (hl : l ∈ L) (lu : l ⊆ U) (out : x ∉ l) :
    #(blocksOn (star (sect q (n+2) L U) x) l) = vol q n := by
  have e := D.lineSum u hl lu (show star (sect q (n+2) L U) x ⊆ sect q (n+2) L U
    from filter_subset _ _)
  have a : ∀ y ∈ l, #(star (star (sect q (n+2) L U) x) y) = vol q (n+1) := by
    intro y hy
    exact D.pair u full hx (lu hy) (by rintro rfl; contradiction)
  rw [sum_congr rfl a,sum_const,smul_eq_mul,D.len hl,D.allPoints u full hx,
    vstep q (n+1)] at e
  have hp := D.hq
  apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
  linarith [vstep q n]

lemma three (u : Space q (n+3) L U) (full : #(sect q (n+2) L U) = vol q (n+3))
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    ∃ A ∈ sect q (n+2) L U, x ∈ A ∧ y ∈ A ∧ z ∈ A := by
  by_cases xy : x = y
  · subst y
    by_cases xz : x = z
    · subst z
      obtain ⟨A,a⟩ := card_pos.mp ((D.allPoints u full hx).symm ▸ vp q (n+2) :
        0 < #(star (sect q (n+2) L U) x))
      exact ⟨A,(ms.mp a).1,(ms.mp a).2,(ms.mp a).2,(ms.mp a).2⟩
    obtain ⟨A,a⟩ := card_pos.mp (show 0 < #(star (star (sect q (n+2) L U) x) z) by
      rw [D.pair u full hx hz xz]; exact vp _ _)
    simp only [ms] at a
    exact ⟨A,a.1.1,a.1.2,a.1.2,a.2⟩
  obtain ⟨l,hl,a,b⟩ := D.join xy
  have lu := u.2 hl a b xy hx hy
  by_cases zl : z ∈ l
  · obtain ⟨A,hA⟩ := card_pos.mp (show 0 < #(blocksOn (sect q (n+2) L U) l) by
      rw [D.lineCount u full hl lu]; exact vp _ _)
    obtain ⟨hA,s⟩ := mo.mp hA
    exact ⟨A,hA,s a,s b,s zl⟩
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < #(blocksOn (star (sect q (n+2) L U) z) l) by
    rw [D.flagCount u full hz hl lu zl]; exact vp _ _)
  simp only [mo,ms] at hA
  exact ⟨A,hA.1.1,hA.2 a,hA.2 b,hA.1.2⟩

lemma avoid (u : Space q (n+1) L U) (many : vol q n < #(sect q n L U)) (x : X) :
    ∃ H ∈ sect q n L U, x ∉ H := by
  by_contra! bad
  have e : sect q n L U = star (sect q n L U) x := by
    ext A
    exact ⟨fun a => ms.mpr ⟨a,bad A a⟩,fun a => (ms.mp a).1⟩
  have t := (D.caps u).2 x
  rw [← e] at t
  exact many.not_ge t


variable {T : Finset X} {G : Fam X}
omit D in
lemma accounting {P A B C : Fam X} (a : A ⊆ P) (b : B ⊆ P) (c : C ⊆ P)
    (ab : Disjoint A B) (ac : Disjoint A C) :
    #A + #B + #C ≤ #P + #(B ∩ C) := by
  have e := card_le_card (union_subset a (union_subset b c))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨ab,ac⟩)] at e
  have t := card_union_add_card_inter B C
  omega

lemma secant (u : Space q (n+3) L U) (full : #(sect q (n+2) L U) = vol q (n+3))
    (sub : G ⊆ sect q (n+2) L U) (hits : ∀ k ∈ G, #(T ∩ k) = 1)
    (st : T ⊆ U) (sz : #T = q+1) (ht : T ∉ L)
    (hl : l ∈ L) (sl : l ⊆ U) (lo : 2 ≤ #(l ∩ T))
    (big : 3 ≤ #(l ∩ T) ∨ #(l ∩ T) = q) :
    #G + 2*q^(n+2) ≤ vol q (n+3) := by
  let P := sect q (n+2) L U
  let d := q^(n+1)
  have hp := D.hq
  have miss : ∀ A ∈ G, ¬ l ⊆ A := by
    intro A ha s
    have e := card_le_card (show l ∩ T ⊆ T ∩ A from fun i hi =>
      mem_inter.mpr ⟨(mem_inter.mp hi).2,s (mem_inter.mp hi).1⟩)
    rw [hits A ha] at e
    omega
  have a : ¬ T ⊆ l := fun s => ht ((eq_of_subset_of_card_le s
    (by rw [sz,D.len hl])).symm ▸ hl)
  obtain ⟨w,wt,wl⟩ := not_subset.mp a
  have stripe : ∀ y ∈ l, ∀ z ∈ T \ l,
      #(star (star P y) z) = vol q (n+1) ∧
      #(star (star P y) z ∩ blocksOn P l) = vol q n := by
    intro y yl z hz
    obtain ⟨zt,zl⟩ := mem_sdiff.mp hz
    have ne : y ≠ z := by rintro rfl; contradiction
    have e : star (star P y) z ∩ blocksOn P l = blocksOn (star P z) l := by
      ext A
      simp only [mem_inter,ms,mo]
      exact ⟨fun t => ⟨⟨t.2.1,t.1.2⟩,t.2.2⟩,
        fun t => ⟨⟨⟨t.1.1,t.2 yl⟩,t.1.2⟩,t.1.1,t.2⟩⟩
    rw [e]
    exact ⟨D.pair u full (sl yl) (st zt) ne,D.flagCount u full (st zt) hl sl zl⟩
  have a1 : ∀ y ∈ l ∩ T, #(star G y) ≤ (q-1)*d := by
    intro y hy
    obtain ⟨yl,yt⟩ := mem_inter.mp hy
    have b := stripe y yl w (mem_sdiff.mpr ⟨wt,wl⟩)
    have e := accounting (P := star P y) (A := star G y) (B := star (star P y) w)
      (C := blocksOn P l) (fun _ h => ms.mpr ⟨sub (ms.mp h).1,(ms.mp h).2⟩)
      (filter_subset _ _) (fun _ h => ms.mpr ⟨(mo.mp h).1,(mo.mp h).2 yl⟩)
      (disjoint_left.mpr (by
        intro A ha hb
        have k : 1 < #(T ∩ A) := one_lt_card.mpr
          ⟨y,mem_inter.mpr ⟨yt,(ms.mp ha).2⟩,w,mem_inter.mpr ⟨wt,(ms.mp hb).2⟩,
            by rintro rfl; contradiction⟩
        rw [hits A (ms.mp ha).1] at k
        omega))
      (disjoint_left.mpr (fun _ ha hc => miss _ (ms.mp ha).1 (mo.mp hc).2))
    rw [b.1,b.2,show #(star P y) = _ from D.allPoints u full (sl yl),
        show #(blocksOn P l) = _ from D.lineCount u full hl sl] at e
    unfold d
    rw [Nat.sub_mul,one_mul]
    rw [vdiff q (n+1),vdiff q n,pow_succ q (n+1)] at e
    have f := Nat.mul_le_mul_right (q^(n+1)) (show 1 ≤ q by omega)
    rw [one_mul,mul_comm q] at f
    rw [mul_comm q]
    omega
  have a2 : ∀ y ∈ l \ T, #(star G y) ≤ #(T \ l)*d := by
    intro y hy
    obtain ⟨yl,yt⟩ := mem_sdiff.mp hy
    have meetT : ∀ A ∈ star G y, #((T \ l) ∩ A) = 1 := by
      intro A ha
      obtain ⟨ga,ya⟩ := ms.mp ha
      have e : (T \ l) ∩ A = T ∩ A := by
        apply Subset.antisymm
        · intro z hz
          exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz).1).1,(mem_inter.mp hz).2⟩
        intro z hz
        obtain ⟨zt,za⟩ := mem_inter.mp hz
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨zt,fun zl => miss A ga
          ((dim (sub ga)).2 hl yl zl (by rintro rfl; contradiction) ya za)⟩,za⟩
      rw [e,hits A ga]
    rw [← PlaneGap.Design.transversalSum meetT]
    apply total_bound
    intro z hz
    have b := stripe y yl z hz
    have v := card_le_card (show star (star G y) z ⊆ star (star P y) z \ blocksOn P l by
      intro A ha
      simp only [ms] at ha
      exact mem_sdiff.mpr ⟨ms.mpr ⟨ms.mpr ⟨sub ha.1.1,ha.1.2⟩,ha.2⟩,fun t =>
        miss A ha.1.1 (mo.mp t).2⟩)
    have c := card_sdiff_add_card_inter (star (star P y) z) (blocksOn P l)
    rw [b.1,b.2,vdiff] at c
    unfold d
    omega
  have sa : #(l \ T) + #(l ∩ T) = q+1 := by rw [card_sdiff_add_card_inter,D.len hl]
  have sb : #(T \ l) + #(l ∩ T) = q+1 := by rw [inter_comm,card_sdiff_add_card_inter,sz]
  have lim : #(l ∩ T) ≤ q := by
    by_contra! e
    have c := eq_of_subset_of_card_le (inter_subset_right : l ∩ T ⊆ T) (by omega)
    exact a (by rw [← c]; exact inter_subset_left)
  have ar : #(T \ l)*#(T \ l) + #(l ∩ T)*(q-1) + 2*q ≤ R q := by
    rcases big with b|b
    · exact PlaneGap.Design.calcBound b lim sb
    rw [b,show #(T \ l) = 1 by omega,Nat.mul_sub,mul_one]
    unfold R
    have := Nat.mul_le_mul_left q (show 1 ≤ q by omega)
    rw [mul_one] at this
    rw [sq]
    omega
  have e : ∑ y ∈ l \ T, #(star G y) + ∑ y ∈ l ∩ T, #(star G y) = #G := by
    have dj : Disjoint (l \ T) (l ∩ T) := disjoint_left.mpr
      (fun z hz wt' => (mem_sdiff.mp hz).2 (mem_inter.mp wt').2)
    have eq : (l \ T) ∪ (l ∩ T) = l := by ext z; simp only [mem_union,mem_sdiff,mem_inter]; tauto
    rw [← sum_union dj,eq]
    exact PlaneGap.Design.transversalSum (fun A h => by rw [inter_comm,D.hit u (sub h) hl sl (miss A h)])
  have t := Nat.add_le_add (total_bound a2) (total_bound a1)
  rw [e,show #(l \ T) = #(T \ l) by omega] at t
  have f := Nat.mul_le_mul_right d ar
  unfold R at f
  unfold d at t f
  rw [vdiff q (n+2),vdiff q (n+1),vdiff q n,pow_succ q (n+2),pow_succ q (n+1)]
  linarith [Nat.zero_le (vol q n)]

lemma tangent (u : Space q (n+3) L U) (full : #(sect q (n+2) L U) = vol q (n+3))
    (sub : G ⊆ sect q (n+2) L U) (hits : ∀ k ∈ G, #(T ∩ k) = 1)
    (st : T ⊆ U) (sz : #T = q+1) (ht : T ∉ L) :
    #G + 2*q^(n+2) ≤ vol q (n+3) := by
  have hp := D.hq
  by_cases big : ∃ l ∈ L, l ⊆ U ∧ 3 ≤ #(l ∩ T)
  · obtain ⟨l,hl,sl,k⟩ := big
    exact D.secant u full sub hits st sz ht hl sl (by omega) (.inl k)
  push Not at big
  by_cases small : q = 2
  · obtain ⟨a,ha,b,hb,ne⟩ := two (s := T) (by omega)
    obtain ⟨l,hl,al,bl⟩ := D.join ne
    have sl := u.2 hl al bl ne (st ha) (st hb)
    have e : 1 < #(l ∩ T) := one_lt_card.mpr ⟨a,mem_inter.mpr ⟨al,ha⟩,b,mem_inter.mpr ⟨bl,hb⟩,ne⟩
    have f := big l hl sl
    exact D.secant u full sub hits st sz ht hl sl e (.inr (by omega))
  let P := sect q (n+2) L U
  have per : ∀ y ∈ T, #(star G y) + 3*q^(n+1) ≤ vol q (n+2) := by
    intro y yt
    let F := star P y
    let S := T.erase y
    have ss : #S = q := by simp [S,card_erase_of_mem yt,sz]
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #S by omega)
    obtain ⟨b,hb,c,hc,bc⟩ := two (s := S.erase a) (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨ba,hb⟩ := mem_erase.mp hb
    obtain ⟨ca,hc⟩ := mem_erase.mp hc
    have pc : ∀ z ∈ S, #(star F z) = vol q (n+1) := fun z hz =>
      D.pair u full (st yt) (st (mem_erase.mp hz).2) (mem_erase.mp hz).1.symm
    have tc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → #(star F i ∩ star F j) = vol q n := by
      intro i hi j hj ne
      obtain ⟨l,hl,il,jl⟩ := D.join ne
      obtain ⟨iy,it⟩ := mem_erase.mp hi
      obtain ⟨jy,jt⟩ := mem_erase.mp hj
      have lu := u.2 hl il jl ne (st it) (st jt)
      have out : y ∉ l := by
        intro yl
        have t := card_le_card (show ({i,j,y} : Finset X) ⊆ l ∩ T by
          exact insert_subset (mem_inter.mpr ⟨il,it⟩) (insert_subset (mem_inter.mpr ⟨jl,jt⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨yl,yt⟩))))
        rw [card_insert_of_notMem (by simp [ne,iy]),card_insert_of_notMem
          (by simp [jy]),card_singleton] at t
        exact (big l hl lu).not_ge t
      have e : star F i ∩ star F j = blocksOn F l := by
        ext A
        simp only [mem_inter,ms,mo]
        exact ⟨fun t => ⟨t.1.1,(dim (ms.mp t.1.1).1).2 hl il jl ne t.1.2 t.2.2⟩,
          fun t => ⟨⟨t.1,t.2 il⟩,t.1,t.2 jl⟩⟩
      rw [e]
      exact D.flagCount u full (st yt) hl lu out
    have sep : ∀ i ∈ S, Disjoint (star G y) (star F i) := by
      intro i hi
      apply disjoint_left.mpr
      intro A ga ia
      obtain ⟨iy,it⟩ := mem_erase.mp hi
      have e : 1 < #(T ∩ A) := one_lt_card.mpr
        ⟨i,mem_inter.mpr ⟨it,(ms.mp ia).2⟩,y,mem_inter.mpr ⟨yt,(ms.mp ga).2⟩,iy⟩
      rw [hits A (ms.mp ga).1] at e
      omega
    have e := accounting (P := F) (A := star G y) (B := star F a ∪ star F b)
      (C := star F c) (fun _ h => ms.mpr ⟨sub (ms.mp h).1,(ms.mp h).2⟩)
      (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      (disjoint_union_right.mpr ⟨sep a ha,sep b hb⟩) (sep c hc)
    have z := card_union_add_card_inter (star F a) (star F b)
    rw [tc a ha b hb ba.symm,pc a ha,pc b hb] at z
    rw [union_inter_distrib_right,pc c hc,show #F = _ from D.allPoints u full (st yt)] at e
    have v := card_union_le (star F a ∩ star F c) (star F b ∩ star F c)
    rw [tc a ha c hc ca.symm,tc b hb c hc bc] at v
    rw [vdiff q n] at z e
    omega
  have e := sum_le_sum per
  rw [sum_add_distrib,PlaneGap.Design.transversalSum hits,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,sz] at e
  have f : vol q (n+1) ≤ 2*q^(n+1) := by
    have h := Nat.mul_le_mul_left (vol q n) hp
    have k := vdiff q n
    have m := vstep q n
    omega
  rw [vstep q (n+2),pow_succ q (n+1)]
  rw [vdiff q (n+1),pow_succ q (n+1)] at e ⊢
  linarith


lemma chart (u : Space q (n+1) L U) (h : H ∈ sect q n L U) (xu : x ∈ U) (out : x ∉ H) :
    ∃ f : X → X, ∀ y ∈ U, f y ∈ H ∧
      (y ≠ x → ∀ l ∈ L, x ∈ l → y ∈ l → f y ∈ l) := by
  have t : ∀ y : X, ∃ p : X, y ∈ U → p ∈ H ∧
      (y ≠ x → ∀ l ∈ L, x ∈ l → y ∈ l → p ∈ l) := by
    intro y
    by_cases yu : y ∈ U
    · by_cases ne : y = x
      · obtain ⟨p,ph⟩ := card_pos.mp (show 0 < #H by rw [(dim h).1]; exact vp _ _)
        exact ⟨p,fun _ => ⟨ph,fun b => False.elim (b ne)⟩⟩
      obtain ⟨l,hl,yl,xl⟩ := D.join ne
      obtain ⟨p,e⟩ := card_eq_one.mp (D.hit u h hl (u.2 hl yl xl ne yu xu) (fun s => out (s xl)))
      have w := mem_inter.mp (show p ∈ H ∩ l by rw [e]; simp)
      refine ⟨p,fun _ => ⟨w.1,?_⟩⟩
      intro _ k hk a b
      rw [D.uniq hk hl b a yl xl ne]
      exact w.2
    exact ⟨x,fun a => False.elim (yu a)⟩
  exact Classical.axiomOfChoice t

omit [DecidableEq X] in
lemma pull {A : Finset X} (ax : x ∈ A) (cl : Flat L A)
    {p : X} (px : p ≠ x) (zx : z ≠ x)
    (r : ∀ l ∈ L, x ∈ l → z ∈ l → p ∈ l) : p ∈ A ↔ z ∈ A := by
  obtain ⟨l,hl,xl,zl⟩ := D.join zx.symm
  have pl := r l hl xl zl
  exact ⟨fun t => cl hl xl pl px.symm ax t zl, fun t => cl hl xl zl zx.symm ax t pl⟩

lemma obstruct (u : Space q (n+4) L U)
    (allH : ∀ A ∈ sect q (n+3) L U, #(sect q (n+2) L A) = vol q (n+3))
    (h : H ∈ sect q (n+3) L U) (xu : x ∈ U) (out : x ∉ H)
    (small : #(star (sect q (n+3) L U) x) < vol q (n+3)) :
    #(star (sect q (n+3) L U) x) + 2*q^(n+2) ≤ vol q (n+3) ∧
    ∃ a ∈ U, ∃ b ∈ U, ∀ A ∈ sect q (n+3) L U, x ∈ A → a ∈ A → b ∉ A := by
  let P := sect q (n+3) L U
  let G := traces P x H
  have tr0 := D.tr u h out (Subset.refl _)
  have ns : ¬ sect q (n+2) L H ⊆ G := by
    intro s
    have e := card_le_card s
    rw [allH H h,show #G = _ from tr0.1] at e
    exact small.not_ge e
  obtain ⟨B,hB,miss⟩ := not_subset.mp ns
  have sub := inside hB
  obtain ⟨f,hf⟩ := D.chart u h xu out
  let S := insert x (U.filter fun y => f y ∈ B)
  have xs : x ∈ S := mem_insert_self _ _
  have su : S ⊆ U := insert_subset xu (filter_subset _ _)
  have fs : ∀ y ∈ U, y ≠ x → (y ∈ S ↔ f y ∈ B) := by
    intro y yu ne
    simp [S,ne,yu]
  have fixedP : ∀ y ∈ H, f y = y := by
    intro y hy
    have ne : y ≠ x := by rintro rfl; contradiction
    obtain ⟨k,hk,a,b⟩ := D.join ne
    obtain ⟨m,v⟩ := hf y (inside h hy)
    by_contra e
    exact out ((dim h).2 hk (v ne k hk b a) a e m hy b)
  have ls : B ⊆ S := by
    intro y hy
    have z := sub hy
    exact (fs y (inside h z) (by rintro rfl; contradiction)).mpr ((fixedP y z).symm ▸ hy)
  have notflat : ¬ Flat L S := by
    intro cl
    have eq := inc (pencil L x S) B
    have a : ∀ k ∈ pencil L x S, #(B ∩ k) = 1 := by
      intro k hk
      obtain ⟨⟨hk,xk⟩,ks⟩ := mp.mp hk
      have sz := D.len hk
      have hp := D.hq
      have yy : ∃ y ∈ k, y ≠ x := by
        by_contra! bad
        have := one xk bad
        omega
      obtain ⟨y,hy,yn⟩ := yy
      have yu := su (ks hy)
      have v := (hf y yu).2 yn k hk xk hy
      have b := (fs y yu yn).mp (ks hy)
      apply one (x := f y) (mem_inter.mpr ⟨b,v⟩)
      intro z hz
      obtain ⟨m,w⟩ := mem_inter.mp hz
      by_contra ne
      exact out ((dim h).2 hk w v ne (sub m) (sub b) xk)
    have b : ∀ y ∈ B, #(star (pencil L x S) y) = 1 := by
      intro y hy
      exact D.through cl xs (ls hy) (by rintro rfl; exact out (sub hy))
    rw [sum_congr rfl a,sum_congr rfl b] at eq
    simp only [sum_const,smul_eq_mul,mul_one] at eq
    have sz := D.replicate cl xs
    rw [eq,(dim hB).1] at sz
    have sp : S ∈ P := sc.mpr ⟨su,sz.symm,cl⟩
    have sa : S ∈ star P x := ms.mpr ⟨sp,xs⟩
    have e := eq_of_subset_of_card_le (subset_inter sub ls)
      (by rw [(dim (D.meet h sp u (by rintro rfl; contradiction))).1,(dim hB).1])
    exact miss (mem_image.mpr ⟨S,sa,e.symm⟩)
  have nf : ∃ j ∈ L, ∃ a b, a ∈ j ∧ b ∈ j ∧ a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ ¬ j ⊆ S := by
    by_contra no
    apply notflat
    intro j hj a b ha hb e u v
    by_contra bad
    exact no ⟨j,hj,a,b,ha,hb,e,u,v,bad⟩

  obtain ⟨j,hj,a,b,aj,bj,ne,as',bs',bad⟩ := nf
  have ju := u.2 hj aj bj ne (su as') (su bs')
  have xj : x ∉ j := by
    intro u
    have v : ∃ z ∈ j, z ∈ S ∧ z ≠ x := by
      by_cases ax : a = x
      · exact ⟨b,bj,bs',fun eq => ne (ax.trans eq.symm)⟩
      · exact ⟨a,aj,as',ax⟩
    obtain ⟨z,zj,zs,zx⟩ := v
    have fz := (fs z (ju zj) zx).mp zs
    have fzj := (hf z (ju zj)).2 zx j hj u zj
    apply bad
    intro w wj
    by_cases wx : w = x
    · exact wx.symm ▸ xs
    apply (fs w (ju wj) wx).mpr
    have fw := hf w (ju wj)
    have e : f w = f z := by
      by_contra n
      exact out ((dim h).2 hj (fw.2 wx j hj u wj) fzj n fw.1 (sub fz) u)
    rwa [e]
  have nx : ∀ z ∈ j, z ≠ x := by intro z hz; rintro rfl; contradiction
  have inj : Set.InjOn f ↑j := by
    intro u hu v hv e
    obtain ⟨ku,hku,xu,uu⟩ := D.join (nx u hu).symm
    obtain ⟨kv,hkv,xv,vv⟩ := D.join (nx v hv).symm
    have fu := hf u (ju hu)
    have fv := hf v (ju hv)
    have un : f u ≠ x := by intro t; exact out (t ▸ fu.1)
    have same := D.uniq hku hkv xu (fu.2 (nx u hu) ku hku xu uu) xv
      (e.symm ▸ fv.2 (nx v hv) kv hkv xv vv) un.symm
    by_contra n
    have eq := D.uniq hj hku hu hv uu (same.symm ▸ vv) n
    exact xj (eq.symm ▸ xu)
  let T := j.image f
  have fa : f a ∈ B ∩ T := mem_inter.mpr ⟨(fs a (ju aj) (nx a aj)).mp as',mem_image_of_mem _ aj⟩
  have fb : f b ∈ B ∩ T := mem_inter.mpr ⟨(fs b (ju bj) (nx b bj)).mp bs',mem_image_of_mem _ bj⟩
  have fn : f a ≠ f b := fun t => ne (inj aj bj t)
  have subT : T ⊆ H := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact (hf z (ju hz)).1
  have nt : T ∉ L := by
    intro ht
    have e := (dim hB).2 ht (mem_inter.mp fa).2 (mem_inter.mp fb).2 fn
      (mem_inter.mp fa).1 (mem_inter.mp fb).1
    exact bad (fun z hz => (fs z (ju hz) (nx z hz)).mpr (e (mem_image_of_mem _ hz)))
  have iffA : ∀ A, x ∈ A → Flat L A → ∀ z ∈ j, f z ∈ A ↔ z ∈ A := by
    intro A xa cl z hz
    have v := hf z (ju hz)
    exact D.pull xa cl (fun e => out (e ▸ v.1)) (nx z hz) (v.2 (nx z hz))
  have noneA : ∀ A ∈ P, x ∈ A → ¬ j ⊆ A := by
    intro A ha xa ja
    have k : H ∩ A ∈ sect q (n+2) L H := D.meet h ha u (by rintro rfl; contradiction)
    have ka : H ∩ A ∈ sect q (n+2) L A := sc.mpr ⟨inter_subset_right,dim k⟩
    have neB : H ∩ A ≠ B := fun e => miss (mem_image.mpr ⟨A,ms.mpr ⟨ha,xa⟩,e⟩)
    have t := D.meet k hB (dim h) neB
    have sat := D.saturated (dim ha) ka (x := x) (fun hx => out (mem_inter.mp hx).1)
      (D.allPoints (dim ha) (allH A ha) xa)
    rw [← sat] at t
    obtain ⟨M,hm,em⟩ := mem_image.mp t
    obtain ⟨hm,xm⟩ := ms.mp hm
    have eq : ∀ z ∈ j, z ∈ M ↔ z ∈ S := by
      intro z hz
      have fz : f z ∈ H ∩ A := mem_inter.mpr
        ⟨(hf z (ju hz)).1,(iffA A xa (dim ha).2 z hz).mpr (ja hz)⟩
      rw [← iffA M xm (dim hm).2 z hz,fs z (ju hz) (nx z hz)]
      have i : f z ∈ H ∩ A ∩ M ↔ f z ∈ H ∩ A ∩ B := by rw [em]
      simpa only [mem_inter, (mem_inter.mp fz).1,(mem_inter.mp fz).2,true_and] using i
    have jm := (dim hm).2 hj aj bj ne ((eq a aj).mpr as') ((eq b bj).mpr bs')
    exact bad (fun z hz => (eq z hz).mp (jm hz))
  have hits : ∀ k ∈ G, #(T ∩ k) = 1 := by
    intro k hk
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
    obtain ⟨hA,xa⟩ := ms.mp hA
    obtain ⟨z,e⟩ := card_eq_one.mp (D.hit u hA hj ju (noneA A hA xa))
    have az := mem_inter.mp (show z ∈ A ∩ j by rw [e]; simp)
    apply one (x := f z) (mem_inter.mpr ⟨mem_image_of_mem _ az.2,mem_inter.mpr
      ⟨(hf z (ju az.2)).1,(iffA A xa (dim hA).2 z az.2).mpr az.1⟩⟩)
    intro v hv
    obtain ⟨ut,ua⟩ := mem_inter.mp hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ut
    have t : w ∈ A ∩ j := mem_inter.mpr ⟨(iffA A xa (dim hA).2 w hw).mp (mem_inter.mp ua).2,hw⟩
    rw [e] at t
    rw [mem_singleton.mp t]
  refine ⟨?_,a,ju aj,b,ju bj,fun A ha xa aa ba =>
    noneA A ha xa ((dim ha).2 hj aj bj ne aa ba)⟩
  rw [← tr0.1]
  exact D.tangent (dim h) (allH H h) tr0.2 hits subT
    ((card_image_of_injOn inj).trans (D.len hj)) nt


lemma force (u : Space q (n+4) L U)
    (allH : ∀ A ∈ sect q (n+3) L U, #(sect q (n+2) L A) = vol q (n+3))
    (many : vol q (n+3) < #(sect q (n+3) L U))
    (near : vol q (n+4) ≤ #(sect q (n+3) L U) + 2*q^(n+3)) :
    #(sect q (n+3) L U) = vol q (n+4) := by
  let P := sect q (n+3) L U
  have cap := (D.caps u).2
  have count : ∑ y ∈ U, #(star P y) = #P * vol q (n+3) := by
    have a : ∀ A ∈ P, #(U ∩ A) = vol q (n+3) := by
      intro A ha
      rw [inter_eq_right.mpr (inside ha),(dim ha).1]
    rw [← inc,sum_congr rfl a,sum_const,smul_eq_mul]
  have ex : ∃ x ∈ U, #(star P x) = vol q (n+3) := by
    by_contra! no
    have b : ∀ x ∈ U, #(star P x) + 2*q^(n+2) ≤ vol q (n+3) := by
      intro x hx
      obtain ⟨H,h,out⟩ := D.avoid u many x
      exact (D.obstruct u allH h hx out (lt_of_le_of_ne (cap x) (no x hx))).1
    have t := sum_le_sum b
    rw [sum_add_distrib,count,sum_const,sum_const,smul_eq_mul,smul_eq_mul,u.1] at t
    have e := Nat.mul_le_mul_right (vol q (n+3)) near
    change vol q (n+4) * _ ≤ (#P + _) * _ at e
    rw [vstep q (n+3)] at t e
    rw [pow_succ q (n+2)] at e
    have hp := D.hq
    linarith [show 0 < q^(n+2) by positivity]
  obtain ⟨w,wu,pw⟩ := ex
  obtain ⟨J,hj,wj⟩ := D.avoid u many w
  have sat := D.saturated u hj wj pw
  obtain ⟨f,hf⟩ := D.chart u hj wu wj
  have reg : ∀ x ∈ U, #(star P x) = vol q (n+3) := by
    intro x hx
    by_contra ne
    obtain ⟨H,h,out⟩ := D.avoid u many x
    obtain ⟨a,ha,b,hb,bad⟩ := (D.obstruct u allH h hx out (lt_of_le_of_ne (cap x) ne)).2
    obtain ⟨C,hc,xc,ac,bc⟩ := D.three (dim hj) (allH J hj)
      (hf x hx).1 (hf a ha).1 (hf b hb).1
    rw [← sat] at hc
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hc
    obtain ⟨hA,wa⟩ := ms.mp hA
    have lift : ∀ z ∈ U, f z ∈ J ∩ A → z ∈ A := by
      intro z hz za
      by_cases zw : z = w
      · rwa [zw]
      have t := hf z hz
      exact (D.pull wa (dim hA).2 (fun e => wj (e ▸ t.1)) zw
        (t.2 zw)).mp (mem_inter.mp za).2
    exact bad A hA (lift x hx xc) (lift a ha ac) (lift b hb bc)
  rw [sum_congr rfl reg,sum_const,smul_eq_mul,u.1] at count
  exact Nat.eq_of_mul_eq_mul_right (vp q (n+3)) count.symm

/- Restriction to the subtype of a closed set, used only for the base case. -/
def lower (U S : Finset X) : Finset ↥U := univ.filter fun z => z.val ∈ S
def raiseS {U : Finset X} (A : Finset ↥U) : Finset X := A.image Subtype.val

omit D in
lemma mr {A : Finset ↥U} {z : ↥U} : z.val ∈ raiseS A ↔ z ∈ A := by
  simp [raiseS]
omit D in
lemma ml {S : Finset X} {z : ↥U} : z ∈ lower U S ↔ z.val ∈ S := by
  simp [lower]
omit D in
lemma rl (s : B ⊆ U) : raiseS (lower U B) = B := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact ml.mp hi
  · intro hz
    exact mem_image.mpr ⟨⟨z,s hz⟩,ml.mpr hz,rfl⟩
omit D in
lemma rs {A : Finset ↥U} : #(raiseS A) = #A :=
  card_image_of_injective _ Subtype.val_injective

lemma base (u : Space q 3 L U) :
    #(sect q 2 L U) = vol q 3 ∨ #(sect q 2 L U) + 2*q^2 ≤ vol q 3 := by
  let M : Fam ↥U := univ.filter (fun l => raiseS l ∈ L)
  let Q : Fam ↥U := (sect q 2 L U).image (lower U)
  have mm : ∀ l, l ∈ M ↔ raiseS l ∈ L := by intro l; simp [M]
  have lift : ∀ l ∈ L, l ⊆ U → lower U l ∈ M := by
    intro l hl s
    rw [mm,rl s]
    exact hl
  have r2 : vol q 2 = R q := by norm_num [vol,R]; ring
  have r3 : vol q 3 = V q := by norm_num [vol,V]; ring
  have E : PlaneGap.Design q M Q := by
    refine ⟨D.hq,?_,?_,?_,?_,?_⟩
    · rw [Fintype.card_coe,u.1,r3]
    · intro l hl
      rw [← rs]
      exact D.len ((mm l).mp hl)
    · intro a b ne
      have ab : a.val ≠ b.val := fun e => ne (Subtype.ext e)
      obtain ⟨l,hl,al,bl⟩ := D.join ab
      exact ⟨lower U l,lift l hl (u.2 hl al bl ab a.property b.property),ml.mpr al,ml.mpr bl⟩
    · intro l m hl hm a b al bl am bm ne
      have e := D.uniq ((mm l).mp hl) ((mm m).mp hm) (mr.mpr al) (mr.mpr bl)
        (mr.mpr am) (mr.mpr bm) (fun h => ne (Subtype.ext h))
      ext z
      rw [← mr,← mr (A := m),e]
    · intro H
      constructor
      · intro h
        obtain ⟨A,hA,rfl⟩ := mem_image.mp h
        constructor
        · rw [← rs,rl (inside hA),(dim hA).1,r2]
        intro l hl a b al bl ne ah bh z zl
        exact ml.mpr ((dim hA).2 ((mm l).mp hl) (mr.mpr al) (mr.mpr bl)
          (fun e => ne (Subtype.ext e)) (ml.mp ah) (ml.mp bh) (mr.mpr zl))
      rintro ⟨sz,cl⟩
      have sub : raiseS H ⊆ U := by
        intro z hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        exact i.property
      refine mem_image.mpr ⟨raiseS H,sc.mpr ⟨sub,?_,?_⟩,?_⟩
      · rw [rs,sz,r2]
      · intro l hl a b al bl ne ah bh z zl
        have s := u.2 hl al bl ne (sub ah) (sub bh)
        let i : ↥U := ⟨a,sub ah⟩
        let j : ↥U := ⟨b,sub bh⟩
        let k : ↥U := ⟨z,s zl⟩
        exact (mr (z := k)).mpr (cl (lift l hl s) ((ml (z := i)).mpr al)
          ((ml (z := j)).mpr bl) (fun e => ne (congrArg Subtype.val e))
          ((mr (z := i)).mp ah) ((mr (z := j)).mp bh) (ml.mpr zl))
      · ext i
        rw [ml,mr]
  have e : #Q = #(sect q 2 L U) := by
    apply card_image_of_injOn
    intro A ha B hb eq
    change lower U A = lower U B at eq
    calc
      A = raiseS (lower U A) := (rl (inside ha)).symm
      _ = raiseS (lower U B) := congrArg raiseS eq
      _ = B := rl (inside hb)
  have g := E.gap
  rw [e,← r3] at g
  exact g

theorem gap (u : Space q (n+3) L U) :
    #(sect q (n+2) L U) = vol q (n+3) ∨
    #(sect q (n+2) L U) + 2*q^(n+2) ≤ vol q (n+3) := by
  induction n generalizing U with
  | zero => exact D.base u
  | succ n ih =>
    by_cases le : #(sect q (n+3) L U) + 2*q^(n+3) ≤ vol q (n+4)
    · exact Or.inr le
    have allH : ∀ A ∈ sect q (n+3) L U, #(sect q (n+2) L A) = vol q (n+3) := by
      intro A ha
      refine (ih (dim ha)).resolve_right ?_
      intro b
      have v := Nat.mul_le_mul_right q b
      have e := D.grow u ha
      apply le
      rw [vstep q (n+3),pow_succ q (n+2)]
      linarith
    have hp := D.hq
    have h : vol q (n+3) < #(sect q (n+3) L U) := by
      have f := Nat.mul_le_mul_right (q^(n+3)) hp
      rw [mul_comm q,← pow_succ] at f
      change 2 * q^(n+3) ≤ q^(n+4) at f
      have e : vol q (n+4) = vol q (n+3) + q^(n+4) := vdiff q (n+3)
      omega
    exact Or.inl (D.force u allH h (le_of_not_ge le))

theorem descent (u : Space q (n+4) L U) (h3 : 3 ≤ q)
    (eq : #(sect q (n+3) L U) + 2*q^(n+3) = vol q (n+4)) :
    ∃ H ∈ sect q (n+3) L U, #(sect q (n+2) L H) + 2*q^(n+2) = vol q (n+3) := by
  have many : vol q (n+3) < #(sect q (n+3) L U) := by
    have f := Nat.mul_le_mul_right (q^(n+3)) h3
    rw [mul_comm q,← pow_succ] at f
    change 3 * q^(n+3) ≤ q^(n+4) at f
    have e : vol q (n+4) = vol q (n+3) + q^(n+4) := vdiff q (n+3)
    have : 0 < q^(n+3) := by positivity
    omega
  by_contra! no
  have allH : ∀ A ∈ sect q (n+3) L U, #(sect q (n+2) L A) = vol q (n+3) := by
    intro A ha
    refine (D.gap (dim ha)).resolve_right ?_
    intro b
    have lt := lt_of_le_of_ne b (no A ha)
    have v := Nat.mul_lt_mul_of_pos_right lt (show 0 < q by omega)
    have e := D.grow u ha
    rw [vstep q (n+3),pow_succ q (n+2)] at eq
    linarith
  have f := D.force u allH many eq.ge
  have : 0 < q^(n+3) := by positivity
  omega


/-- Equality in the extension count makes every trace available from
    every external point, even when the section is itself non-full. -/
lemma extension_eq (u : Space q (n+2) L U) (h : H ∈ sect q (n+1) L U)
    (eq : #(sect q (n+1) L U) = #(sect q n L H)*q+1) (xu : x ∈ U) (out : x ∉ H) :
    traces (sect q (n+1) L U) x H = sect q n L H := by
  let F := sect q (n+1) L U
  have sub : F ⊆ sect q (n+1) L U := Subset.refl _
  have a : ∀ A ∈ F.erase H, #((U \ H) ∩ A) = q^(n+1) := by
    intro A ha
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    have au := inside (sub ha)
    have e : (U \ H) ∩ A = A \ (H ∩ A) := by
      ext z
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun t => ⟨t.2,fun v => t.1.2 v.1⟩,fun t => ⟨⟨au t.1,fun v => t.2 ⟨v,t.1⟩⟩,t.1⟩⟩
    rw [e,card_sdiff_of_subset inter_subset_right,(dim (sub ha)).1,
      (dim (D.meet h (sub ha) u ne.symm)).1,vdiff]
    omega
  have p : ∀ z ∈ U \ H, #(star (F.erase H) z) ≤ #(sect q n L H) := by
    intro z hz
    have e := D.tr u h (mem_sdiff.mp hz).2 (Subset.trans (erase_subset H F) sub)
    rw [← e.1]
    exact card_le_card e.2
  have e : ∑ z ∈ U \ H, #(star (F.erase H) z) = #(U \ H)*#(sect q n L H) := by
    have t : #(F.erase H) = #(sect q n L H)*q := by
      rw [card_erase_of_mem (show H ∈ F from h),show #F = _ from eq]
      omega
    rw [← inc,sum_congr rfl a,sum_const,smul_eq_mul,t,card_sdiff_of_subset (inside h),
      u.1,(dim h).1,vdiff q (n+1),Nat.add_sub_cancel_left,pow_succ q (n+1)]
    ring
  have t := D.tr u h out (Subset.refl _)
  apply eq_of_subset_of_card_le t.2
  rw [t.1,← exactSum p e x (mem_sdiff.mpr ⟨xu,out⟩)]
  apply card_le_card
  exact fun _ m => ms.mpr ⟨(mem_erase.mp (ms.mp m).1).2,(ms.mp m).2⟩

theorem descent_traces (u : Space q (n+4) L U) (h3 : 3 ≤ q)
    (eq : #(sect q (n+3) L U) + 2*q^(n+3) = vol q (n+4)) :
    ∃ H ∈ sect q (n+3) L U, #(sect q (n+2) L H) + 2*q^(n+2) = vol q (n+3) ∧
      ∀ x ∈ U, x ∉ H → traces (sect q (n+3) L U) x H = sect q (n+2) L H := by
  obtain ⟨H,h,g⟩ := D.descent u h3 eq
  refine ⟨H,h,g,fun x hx ho => D.extension_eq u h ?_ hx ho⟩
  rw [vstep q (n+3),pow_succ q (n+2)] at eq
  linarith [congrArg (fun z => z*q) g]

end Net

theorem hyperplane_gap [Fintype X] {P : Fam X} (hq : 2 ≤ q)
    (size : Fintype.card X = vol q (n+3))
    (len : ∀ ⦃l⦄, l ∈ L → #l = q+1)
    (join : ∀ ⦃a b : X⦄, a ≠ b → ∃ l ∈ L, a ∈ l ∧ b ∈ l)
    (uniq : ∀ ⦃l m⦄, l ∈ L → m ∈ L → ∀ ⦃a b : X⦄,
      a ∈ l → b ∈ l → a ∈ m → b ∈ m → a ≠ b → l = m)
    (hypers : ∀ H, H ∈ P ↔ #H = vol q (n+2) ∧ Flat L H) :
    #P = vol q (n+3) ∨ #P + 2*q^(n+2) ≤ vol q (n+3) := by
  have D : Net q L := ⟨hq,len,join,uniq⟩
  have u : Space q (n+3) L univ := ⟨by rw [card_univ,size], fun _ _ _ _ _ _ _ _ _ => subset_univ _⟩
  have e : P = sect q (n+2) L univ := by
    ext H
    rw [hypers,sc]
    exact ⟨fun h => ⟨subset_univ _,h⟩,fun h => h.2⟩
  rw [e]
  exact D.gap u

lemma vol_sum (q n : ℕ) : vol q n = ∑ i ∈ range (n+1), q^i := by
  induction n with
  | zero => simp [vol]
  | succ n ih => rw [sum_range_succ,← ih,vdiff q n]

theorem nonfull_bound [Fintype X] {P : Fam X} (D : Net q L) (hn : 3 ≤ n)
    (size : Fintype.card X = vol q n)
    (hypers : ∀ H, H ∈ P ↔ #H = vol q (n-1) ∧ Flat L H)
    (nonfull : #P ≠ vol q n) : #P ≤ vol q n - 2*q^(n-1) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at hk
  subst n
  rw [show k+3-1 = k+2 by omega] at hypers ⊢
  have e := (hyperplane_gap D.hq size D.len D.join D.uniq hypers).resolve_left nonfull
  omega

end HyperGap
end

#eval Lean.versionString
#print axioms PlaneGap.Design.gap
#print axioms HyperGap.Net.tangent
#print axioms HyperGap.Net.obstruct
#print axioms HyperGap.Net.force
#print axioms HyperGap.Net.base
#print axioms HyperGap.Net.gap
#print axioms HyperGap.Net.descent
#print axioms HyperGap.hyperplane_gap
#print axioms HyperGap.Net.descent_traces
#print axioms HyperGap.vol_sum
#print axioms HyperGap.nonfull_bound

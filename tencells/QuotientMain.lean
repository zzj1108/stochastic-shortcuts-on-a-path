import SymmetryMain

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcuts.Horizon
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {G : Net V}

omit [DecidableEq V] in
theorem trace_one_minors (M : Matrix V V ℚ) (sy : M.transpose=M)
    (q : M*M=(750:ℚ) • M) (tr : M.trace=750) (x y z : V) :
    M x x * M y z = M x y * M x z := by
  have dot (i j : V) : ∑ k, M i k * M j k = 750*M i j := by
    have e : M*M.transpose = (750:ℚ) • M := by rw [sy,q]
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul]
      using congrArg (fun W : Matrix V V ℚ => W i j) e
  have t : ∑ i, M i i = 750 := tr
  let f (i k : V) := (M x x*M i k-M x i*M x k)^2
  have row (i : V) : ∑ k, f i k =
      750*M x x*(M x x*M i i-M x i*M x i) := by
    calc
      _ = ∑ k, (M x x ^ 2 * (M i k*M i k) -
          (2*M x x*M x i) * (M x k*M i k) + M x i ^ 2*(M x k*M x k)) := by
        apply sum_congr rfl
        intro k _
        unfold f
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,dot,dot,dot]
        ring
  have total : ∑ i, ∑ k, f i k = 0 := by
    simp_rw [row]
    rw [← mul_sum,sum_sub_distrib,← mul_sum,t,dot]
    ring
  have nonneg (i k : V) : 0 ≤ f i k := sq_nonneg _
  have r := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
    (fun i => sum_nonneg fun k _ => nonneg i k)).mp total) y
  have h := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (nonneg y)).mp r) z
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

namespace Cells
variable (c : Cells G)

def kernel7 : Matrix V V ℚ :=
  (50:ℚ) • (G.adjQ*c.avg + (8:ℚ) • c.avg) - onesQ V

theorem kernel_sym : c.kernel7.transpose=c.kernel7 := by
  have jt : (onesQ V).transpose=onesQ V := rfl
  rw [kernel7,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_add,
    Matrix.transpose_mul,Matrix.transpose_smul,c.symm,G.adj_symm,c.commute,jt]

theorem kernel_sq (h : Moore G 57) (sz : Fintype.card V = 3250) :
    c.kernel7*c.kernel7 = (750:ℚ) • c.kernel7 := by
  have ej : c.avg * onesQ V = onesQ V := by
    ext x y
    simpa [Matrix.mul_apply,onesQ] using c.row_sum x
  have jt : (onesQ V).transpose=onesQ V := rfl
  have je : onesQ V * c.avg = onesQ V := by
    simpa only [Matrix.transpose_mul,c.symm,jt] using congrArg Matrix.transpose ej
  have aj : G.adjQ * onesQ V = (57:ℚ) • onesQ V := by
    ext x y
    rw [G.mul_row]
    simp [onesQ,h.deg]
  have ja : onesQ V * G.adjQ = (57:ℚ) • onesQ V := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_smul,G.adj_symm,jt]
      using congrArg Matrix.transpose aj
  have jj : onesQ V * onesQ V = (3250:ℚ) • onesQ V := by
    ext x y
    simp [Matrix.mul_apply,onesQ,sz]
  let T := G.adjQ*c.avg
  have te : T*c.avg=T := by unfold T; rw [Matrix.mul_assoc,c.sq]
  have et : c.avg*T=T := by unfold T; rw [← Matrix.mul_assoc,← c.commute];exact te
  have tt : T*T=(56:ℚ) • c.avg + onesQ V - T := by
    change (G.adjQ*c.avg)*T=_
    rw [Matrix.mul_assoc,et]
    unfold T
    rw [← Matrix.mul_assoc,eq_sub_iff_add_eq,← Matrix.add_mul,h.walk_equation,
      Matrix.add_mul,Matrix.smul_mul,one_mul,je]
  have tj : T*onesQ V=(57:ℚ) • onesQ V := by unfold T; rw [Matrix.mul_assoc,ej,aj]
  have jT : onesQ V*T=(57:ℚ) • onesQ V := by
    unfold T
    rw [← Matrix.mul_assoc,ja,Matrix.smul_mul,je]
  unfold kernel7
  change ((50:ℚ) • (T + (8:ℚ) • c.avg) - onesQ V) *
      ((50:ℚ) • (T + (8:ℚ) • c.avg) - onesQ V) =
      (750:ℚ) • ((50:ℚ) • (T + (8:ℚ) • c.avg) - onesQ V)
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mul,Matrix.mul_add,tt,te,et,c.sq,ej,je,jj,tj,jT]
  ext x y
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem kernel_trace (sz : Fintype.card V = 3250)
    (free : ∀ x, Disjoint (G.N x) (c.cell x)) (ten : (univ.image c.cell).card=10) :
    c.kernel7.trace=750 := by
  have a : (G.adjQ*c.avg).trace=0 := by
    apply sum_eq_zero
    intro x _
    change (G.adjQ*c.avg) x x = 0
    rw [c.entry,disjoint_iff_inter_eq_empty.mp (free x)]
    simp
  have j : (onesQ V).trace=3250 := by simp [Matrix.trace,Matrix.diag,onesQ,sz]
  rw [kernel7,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_smul,
      c.count_cells,a,ten,j]
  norm_num

theorem kernel_minors (h : Moore G 57) (sz : Fintype.card V = 3250)
    (free : ∀ x, Disjoint (G.N x) (c.cell x)) (ten : (univ.image c.cell).card=10)
    (x y z : V) : c.kernel7 x x * c.kernel7 y z = c.kernel7 x y * c.kernel7 x z :=
  trace_one_minors _ c.kernel_sym (c.kernel_sq h sz) (c.kernel_trace sz free ten) x y z

def countTo (x y : V) : ℕ := (G.N x ∩ c.cell y).card

theorem kernel_diagonal (free : ∀ x, Disjoint (G.N x) (c.cell x)) (x : V) :
    (c.kernel7 x x + 1) * ((c.cell x).card : ℚ) = 400 := by
  have p : ((c.cell x).card:ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨x,c.self x⟩).ne'
  rw [kernel7,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,c.entry,
    disjoint_iff_inter_eq_empty.mp (free x)]
  simp [onesQ,avg,c.self]
  field_simp
  ring

theorem kernel_entry (x y : V) (ne : c.cell x ≠ c.cell y) :
    (c.kernel7 x y + 1) * ((c.cell y).card : ℚ) = 50 * (c.countTo x y : ℚ) := by
  have p : ((c.cell y).card:ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨y,c.self y⟩).ne'
  have t : y ∉ c.cell x := fun a => ne (c.agree a).symm
  rw [kernel7,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,c.entry]
  simp [onesQ,avg,t,countTo]
  field_simp

theorem size_bound (h : Moore G 57) (sz : Fintype.card V = 3250)
    (free : ∀ x, Disjoint (G.N x) (c.cell x)) (x : V) : (c.cell x).card ≤ 400 := by
  have k : 0 ≤ 750*c.kernel7 x x := by
    have a : c.kernel7*c.kernel7.transpose=(750:ℚ) • c.kernel7 := by
      rw [c.kernel_sym,c.kernel_sq h sz]
    have q := congrArg (fun M : Matrix V V ℚ => M x x) a
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul] at q
    rw [← q]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  have z : 0 ≤ c.kernel7 x x := by linarith
  have t : ((c.cell x).card:ℚ) ≤ 400 := by
    nlinarith [c.kernel_diagonal free x,mul_nonneg z (Nat.cast_nonneg (α:=ℚ) (c.cell x).card)]
  exact_mod_cast t

theorem pair_test (h : Moore G 57) (sz : Fintype.card V = 3250)
    (free : ∀ x, Disjoint (G.N x) (c.cell x)) (ten : (univ.image c.cell).card=10)
    (x y : V) (ne : c.cell x ≠ c.cell y) :
    (c.cell x).card*c.countTo x y = (c.cell y).card*c.countTo y x ∧
    25*c.countTo x y*c.countTo y x + 4*((c.cell x).card+(c.cell y).card) =
      1600+(c.cell x).card*c.countTo x y := by
  let s : ℚ := (c.cell x).card
  let t : ℚ := (c.cell y).card
  let u : ℚ := c.countTo x y
  let v : ℚ := c.countTo y x
  have a : (c.kernel7 x y + 1)*t = 50*u := c.kernel_entry x y ne
  have sy : c.kernel7 y x = c.kernel7 x y :=
    congrArg (fun M : Matrix V V ℚ => M x y) c.kernel_sym
  have b : (c.kernel7 y x + 1)*s = 50*v := c.kernel_entry y x ne.symm
  have bal : s*u=t*v := by
    rw [sy] at b
    linear_combination (t*b-s*a)/50
  have d : (400-s)*(400-t)=(50*u-t)*(50*v-s) := by
    have i : 400-s = c.kernel7 x x*s := by
      have e : (c.kernel7 x x + 1)*s=400 := c.kernel_diagonal free x
      linarith
    have j : 400-t = c.kernel7 y y*t := by
      have e : (c.kernel7 y y + 1)*t=400 := c.kernel_diagonal free y
      linarith
    rw [i,j,← a,← b,sy]
    linear_combination s*t*c.kernel_minors h sz free ten x y y
  have num : 25*u*v+4*(s+t)=1600+s*u := by
    linear_combination -d/100 - bal/2
  unfold s t u v at bal num
  constructor
  · exact_mod_cast bal
  · exact_mod_cast num

#print axioms trace_one_minors
#print axioms kernel_minors
#print axioms size_bound
#print axioms pair_test

theorem row_total (h : Moore G 57) (x : V) :
    ∑ S ∈ univ.image c.cell, (G.N x ∩ S).card = 57 := by
  have a : ∑ S ∈ univ.image c.cell, ∑ _y ∈ (G.N x).filter (fun y => c.cell y=S), 1 =
      ∑ _y ∈ G.N x, (1:ℕ) :=
    sum_fiberwise_of_maps_to (fun y _ => mem_image_of_mem c.cell (mem_univ y)) _
  calc
    _ = ∑ S ∈ univ.image c.cell, ∑ _y ∈ (G.N x).filter (fun y => c.cell y=S), (1:ℕ) := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨y,_,rfl⟩ := mem_image.mp hS
      have e : (G.N x).filter (fun z => c.cell z = c.cell y) = G.N x ∩ c.cell y := by
        ext z
        simp only [mem_filter,mem_inter]
        exact and_congr_right fun _ => ⟨fun f=> f ▸ c.self z, fun hz=>c.agree hz⟩
      simp [e]
    _ = 57 := by rw [a];simp [h.deg]

theorem odd_entry (h : Moore G 57) (free : ∀ x, Disjoint (G.N x) (c.cell x)) (x : V) :
    ∃ y, c.cell x ≠ c.cell y ∧ c.countTo x y % 2 = 1 := by
  by_contra! hj
  have p : 2 ∣ ∑ S ∈ univ.image c.cell, (G.N x ∩ S).card := by
    apply dvd_sum
    intro S hS
    obtain ⟨y,_,rfl⟩ := mem_image.mp hS
    by_cases e : c.cell x = c.cell y
    · rw [← e,disjoint_iff_inter_eq_empty.mp (free x)]
      simp
    have q := hj y e
    unfold countTo at q
    omega
  rw [c.row_total h x] at p
  omega
#print axioms odd_entry
set_option maxRecDepth 8000
def allowedMax (s : ℤ) : Prop := s=325 ∨ s=330 ∨ s=350 ∨ s=375 ∨ s=399 ∨ s=400

instance (s : ℤ) : Decidable (allowedMax s) := by unfold allowedMax;infer_instance

def support67 (s t : ℤ) : Prop :=
  (s=325 → t=325 ∨ t=75) ∧
  (s=330 → t=330 ∨ t=70 ∨ t=15) ∧
  (s=350 → t=350 ∨ t=175 ∨ t=50) ∧
  (s=375 → t=375 ∨ t=250 ∨ t=150 ∨ t=25) ∧
  (s=399 → t=399 ∨ t=57 ∨ t=1) ∧
  (s=400 → 50 ∣ t)

instance (s t : ℤ) : Decidable (support67 s t) := by unfold support67; infer_instance

def test67 (u v : ℤ) : Prop :=
  let d := 4*(u+v)-u*v
  let n := 1600-25*u*v
  let s := v*n/d
  let t := u*n/d
  (d=0 → v*n≠0) ∧
  (s*d=v*n → t*d=u*n → 0<t → t≤400 → s≤400 →
    (u%2=1 → (325≤s → allowedMax s) ∧ (s<400 → 50 ∣ s → ¬ 50 ∣ t)) ∧
    (t≤s → support67 s t))

instance (u v : ℤ) : Decidable (test67 u v) := by unfold test67; infer_instance

theorem table : ∀ (a b : Fin 57), a.val+1≠8 → test67 ((a.val:ℤ)+1) ((b.val:ℤ)+1) := by
  decide +kernel

theorem arithmetic67 (s t u v : ℤ) (hs : 0<s) (ht : 0<t) (bs : s≤400) (bt : t≤400)
    (bu : 0≤u ∧ u≤57) (bv : 0≤v ∧ v≤57) (bal : s*u=t*v)
    (test : 25*u*v+4*(s+t)=1600+s*u) :
    (u%2=1 → (325≤s → allowedMax s) ∧ (s<400 → 50 ∣ s → ¬ 50 ∣ t)) ∧
    (t≤s → support67 s t) := by
  by_cases z : u=0
  · subst u
    simp only [mul_zero,zero_mul,add_zero,zero_add] at test
    unfold support67
    omega
  by_cases e : u=8
  · subst u
    have q : (v-8)*(400-t)=0 := by linear_combination bal + 2*test
    have r := mul_eq_zero.mp q
    unfold support67
    omega
  have vp : 0<v := by
    have p := mul_pos hs (show 0<u by omega)
    rw [bal] at p
    exact pos_of_mul_pos_right p ht.le
  let i : Fin 57 := ⟨(u-1).toNat,by omega⟩
  let j : Fin 57 := ⟨(v-1).toNat,by omega⟩
  have a : i.val+1≠8 := by unfold i; simp; omega
  have b : (i.val:ℤ)+1=u := by unfold i; simp; omega
  have f : (j.val:ℤ)+1=v := by unfold j; simp; omega
  have p := table i j a
  rw [b,f] at p
  let d := 4*(u+v)-u*v
  let n := 1600-25*u*v
  have r : s*d=v*n := by
    unfold d n
    linear_combination 4*bal + v*test
  have l : t*d=u*n := by
    unfold d n
    linear_combination (u-4)*bal + u*test
  have nz : d ≠ 0 := by
    intro x
    exact p.1 x (by rw [← r,x,mul_zero])
  have m : v*n/d=s := by rw [← r,Int.mul_ediv_cancel s nz]
  have w : u*n/d=t := by rw [← l,Int.mul_ediv_cancel t nz]
  unfold test67 at p
  dsimp only at p
  unfold n d at m w
  rw [m,w] at p
  exact p.2 r l ht bt bs

theorem pair_filter (h : Moore G 57) (sz : Fintype.card V = 3250)
    (free : ∀ x, Disjoint (G.N x) (c.cell x)) (ten : (univ.image c.cell).card=10)
    (x y : V) (ne : c.cell x ≠ c.cell y) :
    (c.countTo x y % 2=1 → (325≤(c.cell x).card → allowedMax (c.cell x).card) ∧
       ((c.cell x).card<400 → 50 ∣ (c.cell x).card → ¬50 ∣ (c.cell y).card)) ∧
    ((c.cell y).card ≤ (c.cell x).card → support67 (c.cell x).card (c.cell y).card) := by
  have cnt (w z : V) : c.countTo w z ≤ 57 := by
    unfold countTo
    rw [← h.deg w]
    exact card_le_card inter_subset_left
  have a := c.pair_test h sz free ten x y ne
  have p := arithmetic67 (↑(c.cell x).card) (↑(c.cell y).card)
    (↑(c.countTo x y)) (↑(c.countTo y x))
    (by exact_mod_cast (card_pos.mpr ⟨x,c.self x⟩))
    (by exact_mod_cast (card_pos.mpr ⟨y,c.self y⟩))
    (by exact_mod_cast c.size_bound h sz free x)
    (by exact_mod_cast c.size_bound h sz free y)
    ⟨by omega,by exact_mod_cast cnt x y⟩ ⟨by omega,by exact_mod_cast cnt y x⟩
    (by exact_mod_cast a.1) (by exact_mod_cast a.2)
  exact ⟨fun i=> ⟨fun j=>(p.1 (by omega)).1 (by omega),
      fun j k l=>(p.1 (by omega)).2 (by omega) (by omega) (by omega)⟩,
    fun i=>p.2 (by omega)⟩

theorem total_size (sz : Fintype.card V=3250) :
    ∑ S ∈ univ.image c.cell, S.card = 3250 := by
  have a := sum_fiberwise_of_maps_to (s:=univ) (t:=univ.image c.cell)
    (fun x _ => mem_image_of_mem c.cell (mem_univ x)) (fun _ => (1:ℕ))
  calc
    _ = ∑ S ∈ univ.image c.cell, ∑ _ ∈ univ.filter (fun y => c.cell y=S), (1:ℕ) := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨x,_,rfl⟩ := mem_image.mp hS
      have e : univ.filter (fun z => c.cell z = c.cell x) = c.cell x := by
        ext z
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨fun f=> f ▸ c.self z, fun hz=>c.agree hz⟩
      simp [e]
    _ = 3250 := by rw [a];simp [sz]

theorem maximal (h : Moore G 57) (sz : Fintype.card V=3250)
    (free : ∀ x, Disjoint (G.N x) (c.cell x)) (ten : (univ.image c.cell).card=10) :
    ∃ s : ℤ, (s=325 ∨ s=330 ∨ s=350 ∨ s=375 ∨ s=399) ∧
      ∀ S ∈ univ.image c.cell, support67 s S.card := by
  obtain ⟨S,hS,large⟩ := exists_max_image (univ.image c.cell) Finset.card
    (card_pos.mp (by omega))
  obtain ⟨x,_,rfl⟩ := mem_image.mp hS
  have tot := c.total_size sz
  have lower : 325≤(c.cell x).card := by
    have p := sum_le_sum large
    rw [tot,sum_const,ten,smul_eq_mul] at p
    omega
  obtain ⟨y,ne,odd⟩ := c.odd_entry h free x
  have ok := ((c.pair_filter h sz free ten x y ne).1 odd).1 lower
  have sup : ∀ S ∈ univ.image c.cell, support67 (c.cell x).card S.card := by
    intro S hS
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hS
    by_cases eq : c.cell x=c.cell w
    · rw [eq]
      unfold support67
      omega
    exact (c.pair_filter h sz free ten x w eq).2
      (large _ (mem_image_of_mem c.cell hw))
  refine ⟨(c.cell x).card,?_,sup⟩
  unfold allowedMax at ok
  have no : (c.cell x).card ≠ 400 := by
    intro top
    have divs (z : V) : 50 ∣ (c.cell z).card := by
      have p := sup _ (mem_image_of_mem c.cell (mem_univ z))
      unfold support67 at p
      omega
    have all : ∀ S ∈ univ.image c.cell, S.card=400 := by
      intro S hS
      obtain ⟨w,_,rfl⟩ := mem_image.mp hS
      by_contra neq
      have bd := c.size_bound h sz free w
      obtain ⟨z,nw,o⟩ := c.odd_entry h free w
      exact ((c.pair_filter h sz free ten w z nw).1 o).2 (by omega) (divs w) (divs z)
    have p := sum_congr rfl all
    rw [tot,sum_const,ten,smul_eq_mul] at p
    omega
  omega

def freq (T : Finset (Finset V)) (n : ℕ) := (T.filter fun S => S.card=n).card

omit [Fintype V] [DecidableEq V] in
theorem freq_sum (T : Finset (Finset V)) (p q r s : ℕ)
    (valid : ∀ S ∈ T, S.card=p ∨ S.card=q ∨ S.card=r ∨ S.card=s)
    (ab : p≠q) (ac : p≠r) (ad : p≠s) (bc : q≠r) (bd : q≠s) (cd : r≠s)
    (f : ℕ → ℕ) :
    ∑ S ∈ T, f S.card = f p*freq T p+f q*freq T q+f r*freq T r+f s*freq T s := by
  have aux (a : ℕ) : f a * freq T a =
      ∑ S ∈ T, f a*(if S.card=a then 1 else 0) := by
    rw [← mul_sum,sum_boole]
    simp [freq]
  rw [aux,aux,aux,aux,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro S m
  rcases valid S m with e|e|e|e <;>
    simp [e,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]

omit [Fintype V] [DecidableEq V] in
theorem freq_eqs (T : Finset (Finset V)) (sum : ∑ S ∈ T, S.card=3250)
    (ten : T.card=10) (p q r s : ℕ)
    (valid : ∀ S ∈ T, S.card=p ∨ S.card=q ∨ S.card=r ∨ S.card=s)
    (ab : p≠q) (ac : p≠r) (ad : p≠s) (bc : q≠r) (bd : q≠s) (cd : r≠s) :
    3250=p*freq T p+q*freq T q+r*freq T r+s*freq T s ∧
    10=freq T p+freq T q+freq T r+freq T s := by
  constructor
  · simpa only [sum] using freq_sum T p q r s valid ab ac ad bc bd cd (fun n=>n)
  · simpa [ten] using freq_sum T p q r s valid ab ac ad bc bd cd (fun _=>1)

theorem profiles (h : Moore G 57) (sz : Fintype.card V=3250)
    (free : ∀ x, Disjoint (G.N x) (c.cell x)) (ten : (univ.image c.cell).card=10) :
    let f := freq (univ.image c.cell)
    f 325 = 10 ∨ (f 375 = 6 ∧ f 250 = 4) ∨
      (f 399 = 8 ∧ f 57 = 1 ∧ f 1 = 1) := by
  obtain ⟨s,top,ok⟩ := c.maximal h sz free ten
  let T := univ.image c.cell
  have tot := c.total_size sz
  change ∑ S ∈ T, S.card=3250 at tot
  change T.card=10 at ten
  change ∀ S ∈ T, support67 s S.card at ok
  change freq T 325 = 10 ∨ (freq T 375 = 6 ∧ freq T 250 = 4) ∨
      (freq T 399 = 8 ∧ freq T 57 = 1 ∧ freq T 1 = 1)
  rcases top with rfl|rfl|rfl|rfl|rfl
  · have cts := freq_eqs T tot ten 325 75 320 321
      (fun S m=>by have p:=ok S m; unfold support67 at p; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  · have cts := freq_eqs T tot ten 330 70 15 14
      (fun S m=>by have p:=ok S m; unfold support67 at p; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exfalso
    have d : 260*freq T 70 + 315*freq T 15 + 316*freq T 14 = 50 := by linarith [cts.1,cts.2]
    clear cts
    omega
  · have cts := freq_eqs T tot ten 350 175 50 1
      (fun S m=>by have p:=ok S m; unfold support67 at p; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exfalso
    have d : 175*freq T 175 + 300*freq T 50 + 349*freq T 1 = 250 := by linarith [cts.1,cts.2]
    clear cts
    have e : freq T 50 + freq T 1 = 0 := by omega
    omega
  · have cts := freq_eqs T tot ten 375 250 150 25
      (fun S m=>by have p:=ok S m; unfold support67 at p; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    right;left
    have d : 14*freq T 25 + 9*freq T 150 + 5*freq T 250 = 20 := by linarith [cts.1,cts.2]
    have eq : freq T 25 + freq T 150 = 0 := by
      have e : freq T 25 + freq T 150 ≤ 2 := by omega
      have m : freq T 25 + freq T 150 + 20 = 5*(3*freq T 25 + 2*freq T 150 + freq T 250) := by linarith
      clear d cts
      omega
    omega
  · have cts := freq_eqs T tot ten 399 57 1 0
      (fun S m=>by have p:=ok S m; unfold support67 at p; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    right;right
    have d : 398*freq T 1 + 342*freq T 57 + 399*freq T 0 = 740 := by linarith [cts.1,cts.2]
    have two : freq T 1 + freq T 57 + freq T 0 = 2 := by
      have a : 342*(freq T 1 + freq T 57 + freq T 0) ≤ 740 := by linarith
      have b : 740 ≤ 399*(freq T 1 + freq T 57 + freq T 0) := by linarith
      clear d cts
      omega
    have e : 56*freq T 1 + 57*freq T 0 = 56 := by linarith
    omega

#print axioms pair_filter
#print axioms maximal
#print axioms profiles

end Cells
end Shortcuts.Horizon

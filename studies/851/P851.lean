import Std

/- Finite certificates and interface lemmas for Study 851.
   No graph-existence assertion is assumed or proved by this file. -/
set_option synthInstance.maxSize 5000
set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 24000
namespace S851

def need (p q b : Nat) : Nat :=
  if 57*q ≤ b then 0 else if q ≤ p then 100 else (57*q-b-1)/(q-p)+1

theorem inverse (p q b z : Nat) (a : z ≤ 57)
    (u : p*z+q*(57-z) ≤ b) : need p q b ≤ z := by
  have e := Nat.mul_le_mul_left q a
  rw [Nat.mul_sub] at u
  rw [Nat.mul_comm q 57] at e u
  unfold need
  split
  · omega
  · split
    · next h =>
        have t := Nat.mul_le_mul_right z h
        omega
    · next h =>
        have r : (57*q-b-1)/(q-p) < z := by
          apply (Nat.div_lt_iff_lt_mul (by omega : 0 < q-p)).2
          rw [Nat.mul_comm z, Nat.sub_mul]
          omega
        omega

def oddUp (z : Nat) := z+1-z%2
def first (k d m : Nat) : Nat :=
  let q := min 112 (58+k-d)
  need (2*k+d) q (2700+56*k-((58+m-q)*d-2*k))
def lower (k d T m : Nat) : Nat :=
  max (first k d m)
    (need (2*(k+d)) (min 114 (58+2*k)) (2700+T+56*(k+d)-2*d))

theorem gain (q m d k K N U : Nat)
    (a : m*d ≤ K+2*N) (b : N ≤ k)
    (e : 58*d+K ≤ q*d+U) :
    (58+m-q)*d-2*k ≤ U := by
  rw [Nat.sub_mul, Nat.add_mul]
  omega

theorem liftOdd (k z w a : Nat) (h : w ≤ z)
    (g : a ≤ k+2*oddUp w) : a ≤ k+2*oddUp z := by
  unfold oddUp at *
  omega

abbrev stepOK (k d m a : Nat) := a ≤ k+2*oddUp (lower k d 2700 m)
abbrev prices (k d t b a : Nat) :=
  let z := lower k d t 18
  z ≤ 9 → a ≤ 10*(k+d*z)+b*d

instance (k d m a : Nat) : Decidable (stepOK k d m a) := by unfold stepOK; infer_instance
instance (k d t b a : Nat) : Decidable (prices k d t b a) := by unfold prices; dsimp only; infer_instance

def testRow (k d : Nat) : Bool :=
  let z := lower k d 514 18
  let r := max z (need (2*(k+d)) 114 (3214+56*(k+d)))
  decide (d ≤ k →
    (0 < d →
    stepOK k d 0 14 ∧ stepOK k d 14 16 ∧ stepOK k d 16 18 ∧
    prices k d 2700 0 160 ∧ prices k d 2700 40 700 ∧
    prices k d 2700 29 568 ∧ prices k d 666 20 640 ∧
    prices k d 666 10 480 ∧ prices k d 540 10 600 ∧
    prices k d 540 5 450) ∧
    (k+d < 60 →
    (r < k → 30 ≤ r) ∧
    (0 < d → z+d ≤ k+1 → 31 ≤ z ∧ k ≤ d+38) ∧
    (0 < d → d+30 ≤ k → z ≤ 39 → 31 ≤ z)))

theorem grid : ∀ i : Fin 38, ∀ j : Fin 29,
    testRow (2*i.val+2) (2*j.val) = true := by decide +kernel

theorem highK (k d : Nat) (a : 78 ≤ k) : testRow k d = true := by
  unfold testRow
  dsimp only
  rw [decide_eq_true_eq]
  intro _
  constructor
  · intro _
    unfold stepOK prices
    dsimp only
    omega
  · omega

theorem allRows (k d : Nat) (a : 0 < k) (b : k%2=0)
    (c : d ≤ 56) (e : d%2=0) : testRow k d = true := by
  by_cases h : 78 ≤ k
  · exact highK k d h
  · have g := grid ⟨k/2-1,by omega⟩ ⟨d/2,by omega⟩
    change testRow (2*(k/2-1)+2) (2*(d/2)) = true at g
    rw [show 2*(k/2-1)+2=k by omega, show 2*(d/2)=d by omega] at g
    exact g

theorem transfer (k d z t b a : Nat) (u : lower k d t 18 ≤ z)
    (q : prices k d t b a) (r : z ≤ 9) : a ≤ 10*(k+d*z)+b*d := by
  have v := Nat.mul_le_mul_left d u
  have e : a ≤ 10*(k+d*lower k d t 18)+b*d := q (by omega)
  omega

-- w is the size of the price class, not the later vertex cover.
theorem mixCaps : ∀ i : Fin 169, let w := i.val
    (4550*w ≤ 175500+4*(455*w+w*w) → w ≤ 71) ∧
    (4160*w ≤ 175500+2*(455*w+w*w) → w ≤ 55) ∧
    (3900*w ≤ 175500+(455*w+w*w) → w ≤ 51) := by decide +kernel

structure Prices (R T : Nat) where
  w : Nat
  h : Nat
  l : Nat
  total : T=h+l
  spec : 65*h ≤ 65*l+455*w+w*w
  basic : 16*w ≤ R
  first : 70*w+11*l ≤ R+4*h
  firstSlope : 568*w+110*l ≤ 10*R+29*h
  second : T ≤ 666 → 64*w+11*l ≤ R+2*h ∧ 48*w+11*l ≤ R+h
  third : T ≤ 540 → 60*w+11*l ≤ R+h ∧ 450*w+110*l ≤ 10*R+5*h

theorem cap (R T : Nat) (p : R ≤ 2700) (v : Prices R T) : T ≤ 514 := by
  obtain ⟨w,h,l,t,s,a,b,c,d,e⟩ := v
  have g := mixCaps ⟨w,by omega⟩
  change (4550*w ≤ 175500+4*(455*w+w*w) → w ≤ 71) ∧
    (4160*w ≤ 175500+2*(455*w+w*w) → w ≤ 55) ∧
    (3900*w ≤ 175500+(455*w+w*w) → w ≤ 51) at g
  obtain ⟨x,y,z⟩ := g
  have s1 := Nat.mul_le_mul_right w (x (by omega))
  have u : T ≤ 666 := by omega
  obtain ⟨d1,d2⟩ := d u
  have s2 := Nat.mul_le_mul_right w (y (by omega))
  have f : T ≤ 540 := by omega
  obtain ⟨e1,e2⟩ := e f
  have s3 := Nat.mul_le_mul_right w (z (by omega))
  omega

theorem commonSize (R T w y : Nat) (p : R ≤ 2700) (q : T ≤ 514)
    (a : 60*w ≤ R+T) (b : 121*w ≤ R+T+w*w)
    (c : 32*y ≤ R+2*w) (d : 32*y+28*w ≤ R+T) :
    w ≤ 39 ∧ y ≤ 85 := by
  have f : ∀ i : Fin 54, 121*i.val ≤ 3214+i.val*i.val → i.val ≤ 39 := by
    decide +kernel
  have h : 121*w ≤ 3214+w*w → w ≤ 39 := f ⟨w,by omega⟩
  omega

-- The endpoint inequalities use lower bounds for zero counts.
theorem lightH (k j r : Nat) (a : r+1 ≤ j) (b : j ≤ k)
    (c : r < k → 30 ≤ r) (p : j%2=0) : 32 ≤ j ∧ 32 ≤ k := by omega

theorem lightD (k j d f z t : Nat) (a : z+f ≤ j+1) (b : t+d ≤ k+1)
    (p : j+d ≤ k+f) (q : 2 ≤ f) (u : 2 ≤ d)
    (g : z+d ≤ k+1 → 31 ≤ z ∧ k ≤ d+38)
    (h : f+30 ≤ j → t ≤ 39 → 31 ≤ t) :
    32 ≤ j ∧ 32 ≤ k ∧ 31 ≤ z ∧ 31 ≤ t ∧ k ≤ d+38 ∧ j ≤ f+38 := by omega

theorem matching (k d : Nat) (a : k+d < 60)
    (b : 62 ≤ k) : False := by omega

theorem supportGap : ∀ i : Fin 58, let t := i.val
    t*(59-t) ≤ 85 → t ≤ 1 := by decide +kernel

theorem line (x y z s : Nat) (a : s ≤ 85) (b : x+y+z ≤ 2*s)
    (c : 58 ≤ x) (d : 58 ≤ y) (e : 58 ≤ z) : False := by omega

theorem single (outside branch extra : Nat) (a : outside+58 ≤ 85)
    (b : 56 ≤ branch+outside) (c : branch ≤ extra)
    (d : extra ≤ outside) : False := by omega

theorem privateGrid : ∀ i : Fin 30, ∀ j : Fin 18,
    let v := 2*i.val
    let e := j.val
    20 ≤ v → v ≤ 38+e → 18*652+2701 ≤ 19*(v*(58-v))+18*38*e := by
  decide +kernel

theorem privatePrice (k e v : Nat) (a : 20 ≤ v) (b : v ≤ 38+e)
    (c : v%2=0) (d : 19*(v*(58-v)) ≤ 2700+18*k) :
    653 ≤ k+38*e := by
  by_cases h : 18 ≤ e
  · omega
  · have t := privateGrid ⟨v/2,by omega⟩ ⟨e,by omega⟩
    change 20 ≤ 2*(v/2) → 2*(v/2) ≤ 38+e →
      18*652+2701 ≤ 19*(2*(v/2)*(58-2*(v/2)))+18*38*e at t
    rw [show 2*(v/2)=v by omega] at t
    omega

theorem endCharge (R T n e : Nat) (a : R ≤ 2700) (b : T ≤ 514)
    (c : 2*e ≤ T) (d : 20 ≤ n) (p : 653*n ≤ R+38*e) : False := by omega

structure Vertex where
  k : Nat
  d : Nat
  z : Nat
  pos : 0 < d
  le : d ≤ k
  evenK : k%2=0
  evenD : d%2=0
  lim : d ≤ 56

def budget (v : Vertex) := v.k+v.d*v.z
def cls (v : Vertex) := if v.z ≤ 9 then 1 else 0
def hi (v : Vertex) := if v.z ≤ 9 then v.d else 0
def lo (v : Vertex) := if v.z ≤ 9 then 0 else v.d
def total (s : List Vertex) (f : Vertex → Nat) := (s.map f).sum
def floorOK (s : List Vertex) (b : Nat) :=
  ∀ v ∈ s, b ≤ v.k+2*oddUp v.z
def feedback (s : List Vertex) (T : Nat) :=
  ∀ m t : Nat, m ≤ 18 → T ≤ t → t ≤ 2700 → floorOK s m →
    ∀ v ∈ s, lower v.k v.d t m ≤ v.z

theorem bootstrap (s : List Vertex) (T : Nat) (t : T ≤ 2700)
    (fb : feedback s T) : floorOK s 18 := by
  have nextBound (m a : Nat) (u : m ≤ 18) (p : floorOK s m)
      (h : ∀ v : Vertex, stepOK v.k v.d m a) : floorOK s a := by
    intro v hv
    exact liftOdd _ _ _ _ (fb m 2700 u t (by decide) p v hv) (h v)
  have base (v : Vertex) := allRows v.k v.d (Nat.lt_of_lt_of_le v.pos v.le)
    v.evenK v.lim v.evenD
  simp only [testRow,decide_eq_true_eq] at base
  have i := nextBound 0 14 (by decide) (fun v _ => Nat.zero_le _)
    (fun v => ((base v v.le).1 v.pos).1)
  have j := nextBound 14 16 (by decide) i
    (fun v => ((base v v.le).1 v.pos).2.1)
  exact nextBound 16 18 (by decide) j
    (fun v => ((base v v.le).1 v.pos).2.2.1)

theorem sumPrice (s : List Vertex) (a b : Nat)
    (h : ∀ v ∈ s, v.z ≤ 9 → a ≤ 10*budget v+b*v.d) :
    a*total s cls+110*total s lo ≤ 10*total s budget+b*total s hi := by
  induction s with
  | nil => simp [total]
  | cons v vs ih =>
    have t := ih (fun w hw => h w (by simp [hw]))
    have p := h v (by simp)
    have u : a*cls v+110*lo v ≤ 10*budget v+b*hi v := by
      by_cases r : v.z ≤ 9
      · simpa [cls,lo,hi,r] using p r
      · have g := Nat.mul_le_mul_left v.d (show 10 ≤ v.z by omega)
        simp only [cls,lo,hi,if_neg r,Nat.mul_zero,budget]
        rw [Nat.mul_comm v.d 10] at g
        have hh := v.le
        omega
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at t ⊢
    omega

theorem masterCap (s : List Vertex) (R T : Nat) (r : R ≤ 2700) (t : T ≤ R)
    (fb : feedback s T) (p : total s budget ≤ R)
    (sumD : T=total s hi+total s lo)
    (mix : 65*total s hi ≤ 65*total s lo+455*total s cls+total s cls*total s cls) :
    T ≤ 514 := by
  have m := bootstrap s T (by omega) fb
  have single (u a b : Nat) (e : T ≤ u) (f : u ≤ 2700)
      (h : ∀ v : Vertex, prices v.k v.d u b a) :
      a*total s cls+110*total s lo ≤ 10*R+b*total s hi := by
    have g := sumPrice s a b (fun v hv =>
      transfer _ _ _ _ _ _ (fb 18 u (by decide) e f m v hv) (h v))
    omega
  have base (v : Vertex) := allRows v.k v.d (Nat.lt_of_lt_of_le v.pos v.le)
    v.evenK v.lim v.evenD
  simp only [testRow,decide_eq_true_eq] at base
  have facts (v : Vertex) := ((base v v.le).1 v.pos).2.2.2
  have a := single 2700 160 0 (by omega) (by decide) (fun v => (facts v).1)
  have b := single 2700 700 40 (by omega) (by decide) (fun v => (facts v).2.1)
  have c := single 2700 568 29 (by omega) (by decide) (fun v => (facts v).2.2.1)
  apply cap R T r
  refine ⟨total s cls,total s hi,total s lo,sumD,mix,by omega,by omega,c,?_,?_⟩
  · intro e
    have d := single 666 640 20 e (by decide) (fun v => (facts v).2.2.2.1)
    have f := single 666 480 10 e (by decide) (fun v => (facts v).2.2.2.2.1)
    omega
  · intro e
    have g := single 540 600 10 e (by decide) (fun v => (facts v).2.2.2.2.2.1)
    have h := single 540 450 5 e (by decide) (fun v => (facts v).2.2.2.2.2.2)
    omega

-- Elementary binary calculations after compression to exterior probes.
theorem detectMatching (edge x y a b : Bool)
    (u : edge = true → x=false ∧ y=false)
    (v : (edge ^^ (a && x) ^^ (b && y)) = false) : edge=false := by
  cases edge <;> simp_all

theorem alternatingLine (a b x y : Bool)
    (p : (a && x)=false) (q : (a && y)=(b && x)) :
    (a && y)=false := by
  cases a <;> cases x <;> simp_all

theorem eraseByPivot (diag bit cross rev coeff : Bool)
    (p : diag=false) (q : (rev ^^ (coeff && diag))=false)
    (s : rev=cross) (t : (bit ^^ (coeff && cross))=false) : bit=false := by
  simp_all

theorem adjacentRecovery (edge opposite : Bool)
    (sym : edge=opposite) (readout : (edge ^^ opposite)=edge) :
    edge=false := by cases edge <;> simp_all

theorem ledger (P d b L B m F J : Nat) (h : B%2=0)
    (gap : 0 < B → 2*B ≤ 2700 → False) (p : B ≤ b)
    (e : B=0 → 2229 ≤ b) (y : B ≤ 30*P+m)
    (x : 30*P+d=b+L) (q : 3*F=m+2*J) (v : F%2=0) :
    1352+L ≤ 30*P+d ∧
    (0 < B → 1352 ≤ B ∧ 1352+2*J ≤ 30*P+3*F ∧
      (P=0 → 452 ≤ F ∧ (F=452 → J ≤ 2))) ∧
    (d ≤ 1351 → 0 < P) := by
  have z : B=0 ∨ 1352 ≤ B := by
    by_cases bh : B=0
    · omega
    · by_cases w : 2*B ≤ 2700
      · exact (gap (by omega) w).elim
      · omega
  omega

-- These are evaluations of the Z,Z and Z,M block equations against
-- exterior tests. The construction of the tests is in sections 7 and 8.
structure Probes (M : Type) (H D : M → M → Bool) where
  loop : ∀ i, H i i = false
  symm : ∀ i j, H i j = H j i
  testD : ∀ i j, ∃ p : M, ∃ a b : Bool,
    (D i j = true → D p j = false ∧ D i p = false) ∧
    (D i j ^^ (a && D p j) ^^ (b && D i p)) = false
  testH : (∀ i j, D i j = false) →
    (∃ p : M, ∃ f : M → Bool, ∀ i j, (H i j ^^ (f i && H p j)) = false) ∨
    (∃ a b : M → Bool, ∀ i j, H i j = (a i && b j))

theorem compression {M : Type} {H D : M → M → Bool} (v : Probes M H D) :
    (∀ i j, D i j=false) ∧ (∀ i j, H i j=false) := by
  have e (i j : M) : D i j=false := by
    obtain ⟨p,a,b,x,y⟩ := v.testD i j
    exact detectMatching _ _ _ _ _ x y
  refine ⟨e, ?_⟩
  rcases v.testH e with ⟨p,f,t⟩ | ⟨a,b,t⟩
  · intro i j
    have col (x : M) : H x p=false := by
      have eq := t x p
      simpa [v.loop] using eq
    have z : H p j=false := (v.symm p j).trans (col j)
    simpa [z] using t i j
  · intro i j
    have u := v.symm i j
    have g := v.loop i
    rw [t i j,t j i] at u
    rw [t i i] at g
    rw [t i j]
    exact alternatingLine _ _ _ _ g u

-- A sparse column (i,p,a) represents e_i + a e_p over the binary field.
-- ready i p a means that it is available from an exterior vector t with
-- C-transpose t = 0. block is the tested ZZ identity after expansion.
-- The two alternatives are full image with at most one leakage direction
-- (including zero leakage), or a hyperplane with injective C.
structure Exterior (M : Type) (H D : M → M → Bool) where
  loop : ∀ i, H i i = false
  symm : ∀ i j, H i j = H j i
  disjoint : ∀ i j p, p ≠ i → p ≠ j → D i j = true →
    D p j = false ∧ D i p = false
  ready : M → M → Bool → Prop
  block : ∀ i j p a b, ready i p a → ready j p b →
    (D i j ^^ (a && D p j) ^^ (b && D i p)) = false
  alternatives :
    ((∀ i p, ready i p false) ∧
     ((∀ i j, D i j = false) → ∃ l : M → Bool, ∀ i, ∃ bit : Bool,
       ∀ j, H i j = (bit && l j))) ∨
    (∃ g : M → Bool, (∃ x, g x = true) ∧
      (∀ i j, ∃ p, p ≠ i ∧ p ≠ j ∧ g p = true) ∧
      (∀ i p, g p = true → ready i p (g i)) ∧
      ((∀ i j, D i j = false) → ∀ i p a, ready i p a →
        ∀ j, (H i j ^^ (a && H p j)) = false))

def makeProbes {M : Type} {H D : M → M → Bool} (v : Exterior M H D) :
    Probes M H D where
  loop := v.loop
  symm := v.symm
  testD := by
    intro i j
    rcases v.alternatives with ⟨all,_⟩ | ⟨g,_,large,available,_⟩
    · by_cases h : D i j = true
      · have a := v.block i j i false false (all _ _) (all _ _)
        simp [h] at a
      · exact ⟨i,false,false,fun he => (h he).elim,
          v.block i j i false false (all _ _) (all _ _)⟩
    · obtain ⟨p,hi,hj,hp⟩ := large i j
      exact ⟨p,g i,g j,v.disjoint i j p hi hj,
        v.block i j p (g i) (g j) (available i p hp) (available j p hp)⟩
  testH := by
    intro h
    rcases v.alternatives with ⟨_,lineCase⟩ | ⟨g,⟨p,hp⟩,_,available,inj⟩
    · obtain ⟨l,hl⟩ := lineCase h
      exact Or.inr ⟨fun i => Classical.choose (hl i),l,
        fun i => Classical.choose_spec (hl i)⟩
    · exact Or.inl ⟨p,g,fun i => inj h i p _ (available i p hp)⟩

theorem exteriorCover {M : Type} {H D : M → M → Bool} (v : Exterior M H D) :
    (∀ i j, D i j=false) ∧ (∀ i j, H i j=false) :=
  compression (makeProbes v)

structure PrivateRow where
  k : Nat
  e : Nat
  v : Nat
  low : 20 ≤ v
  high : v ≤ 38+e
  evenV : v%2=0
  weight : 19*(v*(58-v)) ≤ 2700+18*k
def mass (s : List PrivateRow) (f : PrivateRow → Nat) := (s.map f).sum
theorem manyRows (s : List PrivateRow) :
    653*s.length ≤ mass s PrivateRow.k + 38*mass s PrivateRow.e := by
  induction s with
  | nil => simp [mass]
  | cons x xs ih =>
    have v := privatePrice _ _ _ x.low x.high x.evenV x.weight
    simp only [mass, List.map_cons, List.sum_cons,List.length_cons,Nat.mul_add] at ih ⊢
    omega

-- Main graph interface. Each field is a separately stated paper input.
-- Probe construction and the passage from an empty residue to private
-- rows are geometric arguments, not inferred from an SRG type in Lean.
structure SmallData (R : Nat) where
  T : Nat
  s : List Vertex
  bounded : T ≤ R
  localPrice : feedback s T
  replication : total s budget ≤ R
  sumD : T=total s hi+total s lo
  mixing : 65*total s hi ≤ 65*total s lo+455*total s cls+total s cls*total s cls
  w : Nat
  y : Nat
  counts : T ≤ 514 → 60*w ≤ R+T ∧ 121*w ≤ R+T+w*w ∧
    32*y ≤ R+2*w ∧ 32*y+28*w ≤ R+T
  M : Type
  H : M → M → Bool
  D : M → M → Bool
  exterior : T ≤ 514 → w ≤ 39 → y ≤ 85 → Exterior M H D
  recovery : T ≤ 514 → w ≤ 39 → (∀ i j, D i j=false) → (∀ i j, H i j=false) →
    ∃ rows : List PrivateRow, 20 ≤ rows.length ∧ mass rows PrivateRow.k ≤ R ∧
      2*mass rows PrivateRow.e ≤ T

theorem noSmall (R : Nat) (r : R ≤ 2700) (v : SmallData R) : False := by
  have h := masterCap v.s R v.T r v.bounded v.localPrice v.replication v.sumD v.mixing
  obtain ⟨a,b,c,d⟩ := v.counts h
  obtain ⟨w,y⟩ := commonSize R v.T v.w v.y r h a b c d
  obtain ⟨dd,hh⟩ := exteriorCover (v.exterior h w y)
  obtain ⟨rows,p,q,u⟩ := v.recovery h w dd hh
  have z := manyRows rows
  exact endCharge R v.T _ _ r h u p (by omega)

theorem main (P d b L B m F J : Nat) (h : B%2=0)
    (small : 0 < B → 2*B ≤ 2700 → SmallData (2*B))
    (p : B ≤ b) (e : B=0 → 2229 ≤ b) (y : B ≤ 30*P+m)
    (x : 30*P+d=b+L) (q : 3*F=m+2*J) (v : F%2=0) :
    1352+L ≤ 30*P+d ∧
    (0 < B → 1352 ≤ B ∧ 1352+2*J ≤ 30*P+3*F ∧
      (P=0 → 452 ≤ F ∧ (F=452 → J ≤ 2))) ∧
    (d ≤ 1351 → 0 < P) :=
  ledger P d b L B m F J h (fun a c => noSmall _ c (small a c)) p e y x q v

end S851

#print axioms S851.inverse
#print axioms S851.gain
#print axioms S851.liftOdd
#print axioms S851.grid
#print axioms S851.highK
#print axioms S851.allRows
#print axioms S851.transfer
#print axioms S851.mixCaps
#print axioms S851.cap
#print axioms S851.commonSize
#print axioms S851.lightH
#print axioms S851.lightD
#print axioms S851.matching
#print axioms S851.supportGap
#print axioms S851.line
#print axioms S851.single
#print axioms S851.privateGrid
#print axioms S851.privatePrice
#print axioms S851.endCharge
#print axioms S851.bootstrap
#print axioms S851.sumPrice
#print axioms S851.masterCap
#print axioms S851.detectMatching
#print axioms S851.alternatingLine
#print axioms S851.eraseByPivot
#print axioms S851.adjacentRecovery
#print axioms S851.ledger
#print axioms S851.compression
#print axioms S851.exteriorCover
#print axioms S851.manyRows
#print axioms S851.noSmall
#print axioms S851.main

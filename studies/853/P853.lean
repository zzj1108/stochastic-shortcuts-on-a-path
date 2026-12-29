import Std

/- Study 853. Kernel proofs for finite transport records and the
   numerical part of sparse sign classification. The Moore-graph
   constructions of records and matrix hypotheses are in the paper. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace S853

def tot {α : Type} (l : List α) (g : α → Nat) := (l.map g).sum

theorem mono {α : Type} (l : List α) (g h : α → Nat)
    (le : ∀ i, g i ≤ h i) : tot l g ≤ tot l h := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change g x + tot xs g ≤ h x + tot xs h
    exact Nat.add_le_add (le x) ih

def bit (x : Bool) : Nat := if x then 1 else 0
def tri (a b c : Bool) := a ^^ b ^^ c

theorem fourSigns (a b c d e f : Bool) :
    tri a b c = tri (tri a d e) (tri b d f) (tri c e f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

structure Fan where
  x : Bool
  y : Bool
  z : Bool
  parity : tri x y z = true

theorem fanCover (s : List Fan) :
    s.length ≤ tot s (fun i => bit i.x) + tot s (fun i => bit i.y) +
      tot s (fun i => bit i.z) := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    have hp : 1 ≤ bit i.x + bit i.y + bit i.z := by
      rcases i with ⟨a,b,c,h⟩
      cases a <;> cases b <;> cases c <;> revert h <;> decide
    simp only [tot, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

structure Face where
  t : Nat
  odd : Bool
  residual : Nat
  size : t*2 + residual = 54
  rest : residual = 0 ∨ 3 ≤ residual
  sign : residual = 0 → odd = true
  a : Nat
  b : Nat
  c : Nat
  extensions : odd = true → ∃ s : List Fan, s.length = 2917 ∧
    1 + tot s (fun i => bit i.x) ≤ a ∧ 1 + tot s (fun i => bit i.y) ≤ b ∧
    1 + tot s (fun i => bit i.z) ≤ c


-- These constructors connect the local hypotheses to cycle decompositions
-- and the six pair bits on a quadruple. The cycles themselves must be
-- supplied by the matching construction.
def pairs (s : List Nat) := tot s (fun j => if j=2 then 1 else 0)
def leftover (s : List Nat) := tot s (fun j => if j=2 then 0 else j)
def negs (s : List Nat) := tot s (fun j => if j%2=0 then 1 else 0)

theorem cycleTotals (s : List Nat) (deranged : ∀ j ∈ s, 2 ≤ j) :
    2*pairs s + leftover s = s.sum ∧
    (leftover s=0 ∨ 3 ≤ leftover s) ∧
    (leftover s=0 → negs s=pairs s) := by
  induction s with
  | nil => simp [pairs,negs,leftover,tot]
  | cons j s ih =>
    have h := ih (fun a ha => deranged a (List.mem_cons_of_mem _ ha))
    have b := deranged j List.mem_cons_self
    by_cases two : j=2
    · subst j
      simp only [pairs,negs,leftover,tot,List.map_cons,List.sum_cons] at h ⊢
      simp
      omega
    · simp only [pairs,negs,leftover,tot,List.map_cons,List.sum_cons,if_neg two] at h ⊢
      omega

theorem evenCycleLimit (s : List Nat) (deranged : ∀ j ∈ s, 2 ≤ j)
    (size : s.sum=54) (positive : negs s % 2=0) : pairs s ≤ 25 := by
  have h := cycleTotals s deranged
  omega

def signedExtension (a b c d e f : Bool) (neg : tri a b c = true) : Fan :=
  ⟨tri a d e,tri b d f,tri c e f,(fourSigns a b c d e f).symm.trans neg⟩

def fromCycles (s : List Nat) (deranged : ∀ j ∈ s, 2 ≤ j)
    (size : s.sum=54) (a b c : Nat)
    (fans : negs s % 2 = 1 → ∃ l : List Fan, l.length = 2917 ∧
       1 + tot l (fun i => bit i.x) ≤ a ∧ 1 + tot l (fun i => bit i.y) ≤ b ∧
       1 + tot l (fun i => bit i.z) ≤ c) : Face where
  t := pairs s
  odd := decide (negs s % 2 = 1)
  residual := leftover s
  size := by have h := cycleTotals s deranged; omega
  rest := (cycleTotals s deranged).2.1
  sign := by
    have h := cycleTotals s deranged
    simp only [decide_eq_true_eq]
    omega
  a := a
  b := b
  c := c
  extensions := fun ho => fans (of_decide_eq_true ho)

theorem clippedCycle (s : List Nat) (deranged : ∀ j ∈ s, 2 ≤ j)
    (size : s.sum=54) (positive : negs s % 2=0) :
    5*min 4 ((pairs s - 1)+(1-pairs s)) ≤ 5+3*pairs s ∧
    (5*min 4 ((pairs s - 1)+(1-pairs s)) = 5+3*pairs s ↔
      pairs s=0 ∨ pairs s=5) := by
  have h := evenCycleLimit s deranged size positive
  omega

namespace Face
def o (f : Face) := bit f.odd
def u (f : Face) := if f.odd then f.t else 0
def n (f : Face) := if f.odd then 0 else min 1 f.t
def w (f : Face) := if f.odd then f.t else (f.t - 1) + (1 - f.t)
def k (f : Face) := min 4 f.w
def cost (f : Face) := f.a*f.u + f.b*f.u + f.c*f.u

theorem charge (f : Face) : 2920*f.u ≤ f.cost := by
  by_cases h : f.odd = true
  · obtain ⟨s,hs,ha,hb,hc⟩ := f.extensions h
    have cov := fanCover s
    have e : 2920 ≤ f.a + f.b + f.c := by omega
    unfold cost
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ e
  · simp [cost,u,h]

theorem localBounds (f : Face) :
    f.t ≤ f.u + 25*f.n ∧ f.u ≤ f.t ∧
    f.w + f.o + 2*f.n = 1+f.t ∧ f.k ≤ f.w ∧
    3*f.w + 2*f.k + 5*f.o ≤ 5 + 3*f.t + 2*f.u ∧
    (5*f.k + 5*f.o = 5+3*f.t+2*f.u → f.odd = false → f.t=0 ∨ f.t=5) := by
  have a := f.size
  have b := f.rest
  have c := f.sign
  cases h : f.odd <;> simp [k,w,u,o,n,bit,h] at c ⊢ <;> omega
end Face

structure Row where
  l : List Face
  p : Nat
  len : l.length = 3080
  budget : p + tot l Face.t = 1540

namespace Row
def r (i : Row) := tot i.l Face.o
def v (i : Row) := tot i.l Face.u
def a (i : Row) := tot i.l Face.w
def n (i : Row) := tot i.l Face.n
def cost (i : Row) := tot i.l (fun f => i.r * f.u)

theorem factor (l : List Face) (r : Nat) :
    tot l (fun f => r*f.u) = r * tot l Face.u := by
  induction l with
  | nil => simp [tot]
  | cons f l ih =>
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    rw [ih]

theorem costs (i : Row) : i.cost ≤ 1540*i.r := by
  have h := mono i.l Face.u Face.t (fun f => f.localBounds.2.1)
  have b := i.budget
  unfold cost
  rw [factor, Nat.mul_comm 1540]
  exact Nat.mul_le_mul_left _ (by omega)

theorem parts (l : List Face) :
    tot l Face.t ≤ tot l Face.u + 25*tot l Face.n ∧
    tot l Face.w + tot l Face.o + 2*tot l Face.n = l.length + tot l Face.t := by
  induction l with
  | nil => simp [tot]
  | cons f l ih =>
    have h := f.localBounds
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem rounded (i : Row) :
    15*i.a + 13*i.p + 15*i.r ≤ 67440 + 2*i.v ∧
    (15*i.a + 13*i.p + 15*i.r = 67440 + 2*i.v → i.p+i.v=0 → i.n=62) := by
  have h := parts i.l
  have b := i.budget
  have m := i.len
  unfold a r v n
  omega
end Row

theorem faceTotals (l : List Face) :
    2920*tot l Face.u ≤ tot l Face.cost ∧
    tot l Face.k ≤ tot l Face.w ∧
    3*tot l Face.w + 2*tot l Face.k + 5*tot l Face.o ≤
      5*l.length + 3*tot l Face.t + 2*tot l Face.u := by
  induction l with
  | nil => simp [tot]
  | cons f l ih =>
    have h := f.localBounds
    have c := f.charge
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem rowTotals (l : List Row) :
    tot l Row.cost ≤ 1540*tot l Row.r ∧
    15*tot l Row.a + 13*tot l Row.p + 15*tot l Row.r ≤
      67440*l.length + 2*tot l Row.v ∧
    tot l Row.p + tot l (fun i => tot i.l Face.t) = 1540*l.length := by
  induction l with
  | nil => simp [tot]
  | cons i l ih =>
    have h := i.rounded.1
    have c := i.costs
    have b := i.budget
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih b ⊢
    omega

-- An incidence identity for arbitrary weights, including the multiplier r.
structure Census where
  faces : List Face
  rows : List Row
  P : Nat
  count : rows.length = 5187000
  pet : tot rows Row.p = 30*P
  flag : ∀ g : Face → Nat → Nat, tot rows (fun i => tot i.l (fun f => g f i.r)) =
    tot faces (fun f => g f f.a + g f f.b + g f f.c)

theorem sumThree (l : List Face) (g : Face → Nat) :
    tot l (fun f => g f + g f + g f) = 3*tot l g := by
  induction l with
  | nil => simp [tot]
  | cons f l ih =>
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem sumOnes {α : Type} (l : List α) : tot l (fun _ => 1) = l.length := by
  induction l with
  | nil => simp [tot]
  | cons x l ih =>
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

namespace Census
def W (c : Census) := tot c.faces Face.w
def K (c : Census) := tot c.faces Face.k
def O (c : Census) := tot c.faces Face.o
def U (c : Census) := tot c.faces Face.u
def T (c : Census) := tot c.faces Face.t

theorem triple (c : Census) (g : Face → Nat) :
    tot c.rows (fun i => tot i.l g) = 3*tot c.faces g :=
  (c.flag (fun f _ => g f)).trans (sumThree c.faces g)

theorem faceCount (c : Census) : c.faces.length = 5325320000 := by
  have e := c.triple (fun _ => 1)
  have aux (l : List Row) :
      tot l (fun i => tot i.l (fun _ => 1)) = 3080*l.length := by
    induction l with
    | nil => simp [tot]
    | cons i l ih =>
      change tot i.l (fun _ => 1) + tot l (fun i => tot i.l (fun _ => 1)) = _
      rw [sumOnes,i.len,ih,List.length_cons]
      omega
  rw [aux,c.count,sumOnes] at e
  omega

theorem budget (c : Census) :
    146*c.U ≤ 231*c.O ∧ c.T + 10*c.P = 2662660000 ∧ c.K ≤ c.W ∧
    3*c.W+2*c.K+30*c.P+5*c.O ≤ 34614580000+2*c.U ∧
    15*c.W+130*c.P+15*c.O ≤ 116603760000+2*c.U := by
  have a := rowTotals c.rows
  have b := faceTotals c.faces
  have h : tot c.rows Row.cost = tot c.faces Face.cost := c.flag (fun f r => r*f.u)
  have ar : tot c.rows Row.r = 3*c.O := c.triple Face.o
  have av : tot c.rows Row.v = 3*c.U := c.triple Face.u
  have aw : tot c.rows Row.a = 3*c.W := c.triple Face.w
  rw [h,ar,av,aw,c.pet,c.count,c.triple Face.t] at a
  rw [c.faceCount] at b
  unfold W K O U T at *
  omega

theorem absolute (c : Census) :
    73*(3*c.W+2*c.K+30*c.P)+134*c.O ≤ 73*34614580000 ∧
    365*(c.K+6*c.P)+134*c.O ≤ 365*6922916000 ∧
    1095*c.W + 9490*c.P + 864*c.O ≤ 1095*7773584000 ∧
    c.K ≤ 6922916000 ∧ c.W ≤ 7773584000 ∧
    (c.K=6922916000 → c.P=0 ∧ c.O=0 ∧ c.W=c.K) ∧
    (c.W=7773584000 → c.P=0 ∧ c.O=0 ∧ c.K≤5646914000) := by
  have h := c.budget
  omega
end Census

-- On [a,n-a], the product is bounded below by its endpoint value.
theorem productFloor (r a n : Nat) (ha : a ≤ r) (hb : r + a ≤ n) :
    a*(n-a) ≤ r*(n-r) := by
  have h := Nat.mul_le_mul_right (r-a) (show a ≤ n-r by omega)
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm a r] at h
  have h' : a*(n-a) = (n-r)*a + (r-a)*a := by
    rw [← Nat.add_mul,Nat.mul_comm a (n-a)]
    congr 1
    omega
  have m := Nat.mul_le_mul_left (n-r) ha
  rw [h',Nat.mul_comm r (n-r),Nat.sub_mul r a a]
  omega

theorem dichotomy (r O : Nat) (small : O < 813000)
    (paired : r*(2918-r) ≤ 2*O) : r ≤ 749 ∨ 2169 ≤ r := by
  by_cases a : r ≤ 749
  · exact Or.inl a
  by_cases b : 2169 ≤ r
  · exact Or.inr b
  have := productFloor r 750 2918 (by omega) (by omega)
  omega

theorem mistakes (r O : Nat) (small : O < 813000)
    (len : r ≤ 3080) (paired : r*(2918-r) ≤ 2*O) :
    (if 2169 ≤ r then 3080-r else r) ≤ 911 := by
  have := dichotomy r O small paired
  split <;> omega

theorem fourthExists (length a b c : Nat) (h : 2917 ≤ length)
    (x : a ≤ 911) (y : b ≤ 911) (z : c ≤ 911) : a+b+c < length := by omega

theorem supportBound (k O : Nat) (small : O < 813000)
    (mass : 2169*k ≤ 3*O) (isolated : k*(3081-k) ≤ O) : k ≤ 291 := by
  by_cases hk : k ≤ 291
  · exact hk
  have := productFloor k 292 3081 (by omega) (by omega)
  omega

-- Local binary consequences of the Latin-square and central identities.
theorem latinElim (s c a b d e f g : Bool)
    (central : s = (c ^^ d ^^ e)) (latin : c = (a ^^ b ^^ f ^^ g)) :
    s = ((a ^^ b) ^^ (d ^^ f) ^^ (e ^^ g)) := by
  rw [central,latin]
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem parityNeighborhood (h J internal q pairs odd : Nat)
    (first : q + internal = 57*h) (second : pairs + internal ≤ h*(h-1))
    (oddBound : q ≤ odd+pairs) (cap : odd ≤ J) :
    h*(58-h) ≤ J := by
  rw [Nat.mul_sub] at second ⊢
  rw [Nat.mul_one] at second
  rw [Nat.mul_comm h 58]
  have a : internal ≤ 57*h := by omega
  by_cases hh : h=0
  · subst h
    simp
  have b := Nat.mul_le_mul_left h (show 1 ≤ h by omega)
  rw [Nat.mul_one] at b
  omega

theorem splitDegree (h : Nat) (even : h%2=0) (cap : h*(58-h) ≤ 465) :
    h ≤ 8 ∨ 50 ≤ h := by
  by_cases h1 : h ≤ 8
  · exact Or.inl h1
  by_cases h2 : 50 ≤ h
  · exact Or.inr h2
  have := productFloor h 10 58 (by omega) (by omega)
  omega

theorem heavyInCover (h count q light : Nat) (big : 50 ≤ h)
    (mass : 50*count ≤ 930) (pick : count < h → light ≤ 8 ∧ 58 ≤ q+light) :
    50 ≤ q := by
  have := pick (by omega)
  omega

theorem coverEdge (h q q' : Nat) (even : h%2=0) (cap : h*(58-h) ≤ 465)
    (out : 58 ≤ q+h) (heavy : 50 ≤ h → 50 ≤ q') :
    50 ≤ q ∨ 50 ≤ q' := by
  have := splitDegree h even cap
  omega

theorem coverSize (w L : Nat) (hs : L ≤ 465)
    (intersections : 11 ≤ w → 11*50 ≤ L+55) : w ≤ 10 := by omega

-- Reconstruction from private rows. dot denotes the binary scalar product.
theorem privateRows {I J : Type} (X T : I → J → Bool)
    (pick : J → I) (dot : (J → Bool) → (J → Bool) → Bool)
    (unit : ∀ j v, dot (X (pick j)) v = v j)
    (sym : ∀ i k, dot (X i) (T k) = dot (X k) (T i)) :
    (∀ a b, T (pick a) b = T (pick b) a) ∧
    (∀ i j, T i j = dot (X i) (T (pick j))) := by
  constructor
  · intro a b
    rw [← unit b (T (pick a)),sym,unit]
  · intro i j
    rw [← unit j (T i),sym]

theorem columnPrice (s w total outside pos : Nat) (lo : 2 ≤ s)
    (hi : s ≤ w) (small : w ≤ 10) (odd : s*(58-s) ≤ total)
    (loss : total ≤ outside+w) (host : outside ≤ pos+57) : 55-w ≤ pos := by
  have := productFloor s 2 58 lo (by omega)
  omega

theorem twoCentres (w k : Nat) (size : 2 ≤ w) (bound : w ≤ 10)
    (cap : k ≤ 155) (charge : w*(55-w) ≤ k) : w = 2 := by
  by_cases e : w = 2
  · exact e
  have := productFloor w 3 55 (by omega) (by omega)
  omega

theorem starCounts (k O loss : Nat) (leaves : k=2*56)
    (twos : loss=0 ∨ loss=2*(56*55/2)) (inc : O+2*loss=3080*k) :
    k=112 ∧ (O=338800 ∨ O=344960) := by omega

-- The construction of a private cover, and the interpretation of its
-- two columns as the two stars, are geometric inputs, not Lean axioms.
structure Sparse (O U : Nat) where
  k : Nat
  highMass : 2169*k ≤ 3*O
  uniqueFaces : k*(3081-k) ≤ O
  hit : O ≤ 3080*k
  paid : U ≤ 1540*k
  cover : 0 < k → k ≤ 155 → ∃ w L : Nat, 2 ≤ w ∧ L ≤ 465 ∧
    (11 ≤ w → 11*50 ≤ L+55) ∧ w*(55-w) ≤ k ∧
    (w = 2 → k=2*56 ∧ ∃ loss : Nat,
      (loss=0 ∨ loss=2*(56*55/2)) ∧ O+2*loss=3080*k)

theorem classify (O U : Nat) (s : Sparse O U) (small : O < 813000)
    (nz : 0 < O) :
    s.k ≤ 291 ∧ ((s.k=112 ∧ (O=338800 ∨ O=344960)) ∨
      (156 ≤ s.k ∧ 456300 ≤ O)) := by
  have hk := supportBound s.k O small s.highMass s.uniqueFaces
  refine ⟨hk, ?_⟩
  by_cases a : s.k ≤ 155
  · have hit := s.hit
    obtain ⟨w,L,l,ls,me,pr,endp⟩ := s.cover (by omega) a
    obtain ⟨leaves,d,twos,inc⟩ := endp (twoCentres w s.k l (coverSize w L ls me) a pr)
    exact Or.inl (starCounts s.k O d leaves twos inc)
  · have := productFloor s.k 156 3081 (by omega) (by omega)
    have h := s.uniqueFaces
    omega

theorem oddPenalty (O U : Nat) (nz : 0 < O) (fan : 146*U ≤ 231*O)
    (low : O < 813000 → Nonempty (Sparse O U)) :
    (O=338800 ∨ O=344960 ∨ 456300 ≤ O) ∧
    1349040+2*U ≤ 5*O ∧ 4737040+2*U ≤ 15*O := by
  by_cases sm : O < 813000
  · obtain ⟨s⟩ := low sm
    have h := classify O U s sm nz
    have p := s.paid
    have q := s.uniqueFaces
    have v := Nat.mul_le_mul_left s.k (show 2790 ≤ 3081-s.k by omega)
    rw [Nat.mul_comm s.k 2790] at v
    omega
  · omega

theorem signParity (l : List Face) :
    tot l Face.w + tot l Face.o + 2*tot l Face.n = l.length + tot l Face.t :=
  (Row.parts l).2

theorem positiveBounds (c : Census) (nz : 0 < c.O) (even : c.O%2=0)
    (low : c.O < 813000 → Nonempty (Sparse c.O c.U)) :
    (c.O=338800 ∨ c.O=344960 ∨ 456300 ≤ c.O) ∧
    c.K+6*c.P ≤ 6922646192 ∧ c.W ≤ 7773268196 ∧
    15*c.W+130*c.P+4737040 ≤ 116603760000 := by
  have h := c.budget
  have m := oddPenalty c.O c.U nz h.1 low
  have q := signParity c.faces
  rw [c.faceCount] at q
  change c.W + c.O + _ = 5325320000 + c.T at q
  omega

theorem zeroRow (k r p : Nat) (small : k ≤ 291)
    (spread : r ≤ k ∨ 3081 ≤ r+k) (zero : r=1540+p) :
    1250 ≤ p ∧ 2790 ≤ r := by omega

theorem correctionCount (d z P : Nat) (allrows : d+z=5187000)
    (high : z ≤ 291) (budget : 1250*z ≤ 30*P) :
    5186709 ≤ d ∧ (P=0 → d=5187000) := by omega


-- All-even tables. Within one host neighbourhood the r bits have
-- a common vertex-potential term in addition to the three C bits.
theorem centralZero (a b c x y z l m n : Bool)
    (ab : (a ^^ x ^^ y ^^ l ^^ m) = false)
    (ac : (b ^^ x ^^ z ^^ l ^^ n) = false)
    (bc : (c ^^ y ^^ z ^^ m ^^ n) = false) :
    tri a b c = false := by
  unfold tri
  have h : ((a ^^ x ^^ y ^^ l ^^ m) ^^ (b ^^ x ^^ z ^^ l ^^ n) ^^
    (c ^^ y ^^ z ^^ m ^^ n)) = false := by rw [ab,ac,bc]; decide
  simpa only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm,
    Bool.xor_self,Bool.false_xor,Bool.xor_false] using h

theorem activeRoots (k roots : Nat) (small : k ≤ 291) (cuts : 56*roots ≤ k) :
    roots ≤ 5 := by omega

theorem outsideZero (H : Nat) (cap : H ≤ 5*57)
    (layers : 0 < H → 1+52+52*51 ≤ H) : H=0 := by omega

theorem noSmallEven (k roots : Nat) (small : k ≤ 291) (cuts : 56*roots ≤ k)
    (support : 0 < k → 3 ≤ roots ∧ 110*roots ≤ k) : k=0 := by
  have := activeRoots k roots small cuts
  omega

theorem evenAlternative (c : Census) (even : c.O%2=0)
    (geometry : c.O < 813000 → ∃ k roots : Nat, 2169*k ≤ 3*c.O ∧
       k*(3081-k) ≤ c.O ∧ c.O ≤ 3080*k ∧ 56*roots ≤ k ∧
       (0 < k → 3 ≤ roots ∧ 110*roots ≤ k)) :
    c.O=0 ∨ (813000 ≤ c.O ∧ c.K+6*c.P ≤ 6922617528 ∧ c.W ≤ 7772942508) := by
  by_cases sm : c.O < 813000
  · obtain ⟨k,r,m,b,h,cut,supp⟩ := geometry sm
    have := noSmallEven k r (supportBound k c.O sm m b) cut supp
    omega
  · have := c.absolute
    have t := c.budget.2.1
    have q := signParity c.faces
    rw [c.faceCount] at q
    change c.W + c.O + _ = 5325320000 + c.T at q
    omega

end S853
#print axioms S853.mono
#print axioms S853.fourSigns
#print axioms S853.fanCover
#print axioms S853.Face.charge
#print axioms S853.Face.localBounds
#print axioms S853.Row.factor
#print axioms S853.Row.costs
#print axioms S853.Row.parts
#print axioms S853.Row.rounded
#print axioms S853.faceTotals
#print axioms S853.rowTotals
#print axioms S853.sumThree
#print axioms S853.sumOnes
#print axioms S853.Census.triple
#print axioms S853.Census.faceCount
#print axioms S853.Census.budget
#print axioms S853.Census.absolute
#print axioms S853.productFloor
#print axioms S853.dichotomy
#print axioms S853.mistakes
#print axioms S853.fourthExists
#print axioms S853.supportBound
#print axioms S853.latinElim
#print axioms S853.parityNeighborhood
#print axioms S853.splitDegree
#print axioms S853.heavyInCover
#print axioms S853.coverEdge
#print axioms S853.coverSize
#print axioms S853.privateRows
#print axioms S853.columnPrice
#print axioms S853.twoCentres
#print axioms S853.starCounts
#print axioms S853.classify
#print axioms S853.oddPenalty
#print axioms S853.signParity
#print axioms S853.positiveBounds
#print axioms S853.zeroRow
#print axioms S853.correctionCount
#print axioms S853.centralZero
#print axioms S853.activeRoots
#print axioms S853.outsideZero
#print axioms S853.noSmallEven
#print axioms S853.evenAlternative
#print axioms S853.cycleTotals
#print axioms S853.evenCycleLimit
#print axioms S853.clippedCycle

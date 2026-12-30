import Std
/- Study 854. Finite signs, support estimates and small trace calculations.
   The incidence, signing and graph constructions are in the manuscript. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace S854



-- The cone estimate: among 3136 columns at most 57 neighbours
-- of any given column have to be excluded.
theorem minority (s : Nat) (cap : s ≤ 1568) :
    1511*s ≤ s*(3136-s-57) := by
  rw [Nat.mul_comm 1511]
  exact Nat.mul_le_mul_left _ (by omega)

theorem coneBound (O k miss : Nat) (small : O < 3076700)
    (cross : 1511*miss ≤ 2*57*3*O)
    (switch : 3250*k ≤ 3250*1596+3*O+miss) : k ≤ 4650 := by omega

theorem minorityCut (t : Nat) (half : t ≤ 28) :
    29*t ≤ t*(57-t) := by
  rw [Nat.mul_comm 29]
  exact Nat.mul_le_mul_left _ (by omega)

theorem cutSide (j t : Nat) (small : t ≤ 160) (half : j ≤ 1625)
    (paths : j*(3250-j) ≤ 113*t) (simple : j*(58-j) ≤ t) :
    j ≤ 2 := by
  have h := Nat.mul_le_mul_left j (show 1625 ≤ 3250-j by omega)
  rw [Nat.mul_comm j 1625] at h
  have h' := Nat.mul_le_mul_left j (show 47 ≤ 58-j by omega)
  rw [Nat.mul_comm j 47] at h'
  have h'' := Nat.mul_le_mul_left j (show 55 ≤ 58-j by omega)
  rw [Nat.mul_comm j 55] at h''
  omega

theorem signingSize (k t j m : Nat) (cap : k ≤ 4650) (degs : 29*t ≤ k)
    (half : j ≤ 1625) (paths : j*(3250-j) ≤ 113*t) (simple : j*(58-j) ≤ t)
    (edges : 2*m ≤ 2*t+j*(j-1)) : m ≤ 161 := by
  have s := cutSide j t (by omega) half paths simple
  have := Nat.mul_le_mul s (show j-1 ≤ 1 by omega)
  omega

theorem noSkew (k t : Nat) (cap : k ≤ 4650) (degs : 29*t ≤ k)
    (pentagons : 58094400 ≤ 3136*t) : False := by omega

-- Pair prices are proved from nonnegative products.
theorem edgePrice (x y : Nat) (l : x ≤ 28) (r : y ≤ 28) :
    28*(x+y) ≤ 784+x*y := by
  have h := Nat.mul_le_mul_right (28-y) l
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm x 28] at h
  rw [Nat.mul_add]
  omega

theorem hexFloor (s : Nat) (bound : s ≤ 6) :
    s ≤ s%2 + s*(s-1) := by
  have : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 := by omega
  rcases this with h|h|h|h|h|h|h <;> subst s <;> decide

-- a is twice the number of incident unordered pairs of marked edges.
structure Budget (O m a : Nat) : Prop where
  tracePairs : 344960*m ≤ O + 6050*a + 110*(m*(m-1))
  degrees : 28*(a+2*m) ≤ 784*m+2*(m*m)
  allPairs : a ≤ m*(m-1)

theorem firstCut (O m a : Nat) (small : O < 3076700)
    (b : Budget O m a) (cap : m ≤ 161) : m ≤ 31 := by
  have h := Nat.mul_le_mul_left m cap
  have g := Nat.mul_le_mul_left m (show m-1 ≤ 160 by omega)
  rw [Nat.mul_comm m 161] at h
  rw [Nat.mul_comm m 160] at g
  have d := b.degrees
  have p := b.tracePairs
  omega

theorem secondCut (O m a : Nat) (small : O < 3076700)
    (b : Budget O m a) (cap : m ≤ 31) : m ≤ 18 := by
  have h := Nat.mul_le_mul_left m cap
  have g := Nat.mul_le_mul_left m (show m-1 ≤ 30 by omega)
  rw [Nat.mul_comm m 31] at h
  rw [Nat.mul_comm m 30] at g
  have d := b.degrees
  have p := b.tracePairs
  omega

theorem thirdCut (O m a : Nat) (small : O < 3076700)
    (b : Budget O m a) (cap : m ≤ 18) : m ≤ 10 := by
  have q := b.allPairs
  have p := b.tracePairs
  have step (i : Nat) (hi : m ≤ i) :
      (344960 - 6160*(i-1))*m ≤ O := by
    have g := Nat.mul_le_mul_right m (show m-1 ≤ i-1 by omega)
    rw [Nat.mul_comm (m-1) m] at g
    rw [Nat.sub_mul, Nat.mul_assoc 6160]
    omega
  have l := step 18 cap
  have e := step 12 (by omega)
  have f := step 11 (by omega)
  omega

theorem parityKernel (m f : Nat) (cap : m ≤ 18)
    (ends : f ≤ 2*m) (syndrome : f=0 ∨ 58 ≤ f ∨ 3250 ≤ 57*f) : f=0 := by omega

theorem finalCut (O m a : Nat) (small : O < 3076700)
    (b : Budget O m a) (cap : m ≤ 10)
    (euler : m=10 → a ≤ 6*m) : m ≤ 9 := by
  have p := b.tracePairs
  by_cases h : m=10
  · subst m
    have := euler rfl
    omega
  · omega

structure Reduction (O m : Nat) where
  k : Nat
  miss : Nat
  t : Nat
  j : Nat
  a : Nat
  f : Nat
  cross : 1511*miss ≤ 2*57*3*O
  switch : 3250*k ≤ 3250*1596+3*O+miss
  cuts : 29*t ≤ k
  half : j ≤ 1625
  paths : j*(3250-j) ≤ 113*t
  simple : j*(58-j) ≤ t
  rep : 2*m ≤ 2*t+j*(j-1)
  costs : Budget O m a
  ends : f ≤ 2*m
  kernel : f=0 ∨ 58 ≤ f ∨ 3250 ≤ 57*f
  cycles : f=0 → m=10 → a ≤ 6*m
  girth : f=0 → 0<m → 5 ≤ m

theorem reduce (O m : Nat) (small : O < 3076700) (r : Reduction O m) :
    r.f=0 ∧ (m=0 ∨ 5 ≤ m) ∧ m ≤ 9 := by
  have kc := coneBound O r.k r.miss small r.cross r.switch
  have h := signingSize r.k r.t r.j m kc r.cuts r.half r.paths r.simple r.rep
  have g := secondCut O m r.a small r.costs (firstCut O m r.a small r.costs h)
  have z := parityKernel m r.f g r.ends r.kernel
  have top := thirdCut O m r.a small r.costs g
  have minc := r.girth z
  exact ⟨z,by omega,finalCut O m r.a small r.costs top (r.cycles z)⟩

namespace Trace
abbrev Row := List Int
abbrev Mat := List Row
def add (a b : Mat) := List.zipWith (List.zipWith (· + ·)) a b
def sub2 (a b : Mat) := List.zipWith (List.zipWith (fun x y : Int => x-2*y)) a b
def dot (a b : Row) := (List.zipWith (· * ·) a b).sum
def transpose (m : Mat) : Mat := (List.range m.length).map fun i => m.map fun r => r[i]?.getD 0
def times (a b : Mat) : Mat :=
  let c := transpose b
  a.map fun r => c.map (dot r)
def trMul (a b : Mat) : Int :=
  (List.zipWith dot a (transpose b)).sum

def cycleEdge (n i j : Nat) : Bool := (i+1)%n == j || (j+1)%n == i
def chord (n i j : Nat) (c : List Nat) : Bool :=
  ((i+4)%n == j && c.contains i) || ((j+4)%n == i && c.contains j)

-- Restrict A^s to a cycle and the chosen chords; A^2 = 56I - A + J.
def restrictPower (n : Nat) (c : List Nat) (s : Nat) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    let a : Int := if cycleEdge n i j || chord n i j c then 1 else 0
    let d : Int := if i=j then 1 else 0
    match s with
    | 0 => d
    | 1 => a
    | 2 => 56*d - a + 1
    | 3 => 57*a - 56*d + 56
    | 4 => 3192*d - 113*a + 3249
    | _ => 3305*a - 6328*d + 185080

def tally (n : Nat) (c : List Nat) : Int :=
  let h := restrictPower n [] 1
  let b1 := times h (restrictPower n c 1)
  let b2 := times h (restrictPower n c 2)
  let b3 := times h (restrictPower n c 3)
  let b4 := times h (restrictPower n c 4)
  let z1 := sub2 b1 (times h h)
  let z2 := sub2 b2 (add (times h b1) (times z1 h))
  let z3 := sub2 b3 (add (times h b2) (add (times z1 b1) (times z2 h)))
  let z4 := sub2 b4 (add (times h b3) (add (times z1 b2)
                 (add (times z2 b1) (times z3 h))))
  3*trMul h (restrictPower n c 5) -
    (5*trMul h b4 + 4*trMul z1 b3 + 3*trMul z2 b2 + 2*trMul z3 b1 + trMul z4 h)

-- The representatives are up to rotation and reflection of the support.
def reps : List (Nat × List Nat) :=
  [(5,[]),(6,[]),(7,[]),(8,[]),(8,[0]),(8,[0,2]),
   (9,[]),(9,[0]),(9,[0,2]),(9,[0,3]),(9,[0,3,6])]
def values : List Nat :=
  [1664300,1997136,2329964,2662784,2661968,2661120,
   2995596,2994788,2993964,2993964,2993132]
def evalPair (r : Nat × List Nat) := tally r.1 r.2
theorem calc0 : tally 5 [] = 3*1664300 := by decide +kernel
theorem calc1 : tally 6 [] = 3*1997136 := by decide +kernel
theorem calc2 : tally 7 [] = 3*2329964 := by decide +kernel
theorem calc3 : tally 8 [] = 3*2662784 := by decide +kernel
theorem calc4 : tally 8 [0] = 3*2661968 := by decide +kernel
theorem calc5 : tally 8 [0, 2] = 3*2661120 := by decide +kernel
theorem calc6 : tally 9 [] = 3*2995596 := by decide +kernel
theorem calc7 : tally 9 [0] = 3*2994788 := by decide +kernel
theorem calc8 : tally 9 [0, 2] = 3*2993964 := by decide +kernel
theorem calc9 : tally 9 [0, 3] = 3*2993964 := by decide +kernel
theorem calc10 : tally 9 [0, 3, 6] = 3*2993132 := by decide +kernel

theorem table : reps.map evalPair = values.map (fun n : Nat => 3*(n:Int)) := by
  simp only [reps, List.map_cons, List.map_nil, evalPair,calc0,calc1,calc2,calc3,
    calc4,calc5,calc6,calc7,calc8,calc9,calc10]
  rfl

theorem minimum (O : Nat) (pos : O ∈ values) :
    1664300 ≤ O ∧ (O=1664300 ∨ 1997136 ≤ O) := by
  simp [values] at pos
  omega

theorem spectrum (O n : Nat) (c : List Nat) (repr : (n,c) ∈ reps)
    (trace : 3*(O:Int) = tally n c) : O ∈ values := by
  have h : 3*(O:Int) ∈ reps.map evalPair := by
    rw [trace]
    exact List.mem_map.mpr ⟨(n,c),repr,rfl⟩
  rw [table] at h
  obtain ⟨a,ha,e⟩ := List.mem_map.mp h
  have eq : a=O := by omega
  rw [← eq]
  exact ha
end Trace

theorem lowSpectrum (O m : Nat) (small : O < 3076700) (r : Reduction O m)
    (empty : m=0 → O=0)
    (shape : r.f=0 → 5 ≤ m → m ≤ 9 → ∃ c, (m,c) ∈ Trace.reps ∧
      3*(O:Int)=Trace.tally m c) :
    O=0 ∨ (O ∈ Trace.values ∧ 1664300 ≤ O) := by
  obtain ⟨f,h,b⟩ := reduce O m small r
  rcases h with e | g
  · exact Or.inl (empty e)
  obtain ⟨c,rep,t⟩ := shape f g b
  have mem := Trace.spectrum O m c rep t
  exact Or.inr ⟨mem,(Trace.minimum O mem).1⟩


-- Retain the weighted charges from Study 853.
theorem switchPrice (x y : Nat) (l : x ≤ 1596) (r : y ≤ 1596) :
    1596*(x+y) ≤ 1596*1596+x*y := by
  have h := Nat.mul_le_mul_right (1596-y) l
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm x 1596] at h
  rw [Nat.mul_add]
  omega

theorem midPrice (O U k miss sumSq : Nat)
    (lo : 3076700 ≤ O) (hi : O < 4000000)
    (cross : 1511*miss ≤ 2*57*3*O)
    (switch : 3250*k ≤ 3250*1596+3*O+miss)
    (inc : 3137*k ≤ O+sumSq)
    (sum : 1596*sumSq ≤ 1596*1596*k+2*(k*k))
    (paid : U ≤ 1540*k) : 6627500+2*U ≤ 5*O := by
  have hk : k ≤ 5600 := by omega
  have g := Nat.mul_le_mul_right k hk
  have b : sumSq ≤ 1604*k := by omega
  omega

theorem smallPrice (O U m : Nat) (lo : 0 < O) (hi : O < 3076700)
    (floor : 1664300 ≤ O) (m5 : m=5 ∨ (m ≤ 9 ∧ 1997136 ≤ O))
    (paid : U ≤ 1540*(110*m)) :
    6627500+2*U ≤ 5*O ∧ 23270500+2*U ≤ 15*O := by omega

theorem newWeights (O U P K W : Nat) (fan : 146*U ≤ 231*O)
    (clip : 5*K+30*P+5*O ≤ 34614580000+2*U)
    (full : 15*W+130*P+15*O ≤ 116603760000+2*U)
    (par : W%2=0)
    (low : O < 3076700 → 6627500+2*U ≤ 5*O ∧ 23270500+2*U ≤ 15*O)
    (mid : 3076700 ≤ O → O < 4000000 → 6627500+2*U ≤ 5*O) :
    K+6*P ≤ 6921590500 ∧ W ≤ 7772032632 := by
  by_cases h : O < 3076700
  · have := low h
    omega
  by_cases g : O < 4000000
  · have := mid (by omega) g
    omega
  · omega

theorem rowSplit (r p : Nat) (zeroSign : r ≤ 224 ∨ 2858 ≤ r)
    (cancel : r=1540+p) : 1318 ≤ p := by omega

theorem correctionMass (P d m : Nat) (fixed : m ≤ 9)
    (count : 5187000 ≤ d+110*m)
    (budget : 1318*(5187000-d) ≤ 30*P) :
    5186010 ≤ d ∧ (P=0 → 5187000 ≤ d) := by omega


theorem phase (a b c d e g : Bool) :
    ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ g)) =
    ((b ^^ c) ^^ (d ^^ e) ^^ (g ^^ a)) := by
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem rowHigh (s t bad r : Nat) (l : s ≤ 112) (h : t ≤ 112)
    (exceptions : bad+2 ≤ s+t) (fan : 3080 ≤ r+bad) :
    2858 ≤ r := by omega

theorem rowLow (s t r : Nat) (l : s ≤ 112) (h : t ≤ 112)
    (paid : r ≤ s+t) : r ≤ 224 := by omega

theorem separation (O m : Nat) (c : List Nat) (rep : (m,c) ∈ Trace.reps)
    (tr : 3*(O:Int)=Trace.tally m c) :
    m=5 ∨ (m ≤ 9 ∧ 1997136 ≤ O) := by
  have h := (Trace.minimum O (Trace.spectrum O m c rep tr)).2
  simp [Trace.reps] at rep
  rcases rep with r|r|r|r|r|r|r|r|r|r|r <;> obtain ⟨rfl,rfl⟩ := r
  all_goals simp only [Trace.calc0, Trace.calc1, Trace.calc2, Trace.calc3, Trace.calc4,
    Trace.calc5, Trace.calc6, Trace.calc7, Trace.calc8, Trace.calc9, Trace.calc10] at tr
  all_goals omega


namespace Example

def seed : List (List Nat) :=
 [[0,1,2,3,4,5,6,7],[1,2,0,4,5,6,7,3],[2,0,1,5,6,7,3,4],
  [3,4,6,1,7,2,5,0],[4,5,7,0,1,3,2,6],[5,6,3,7,0,1,4,2],
  [6,7,4,2,3,0,1,5],[7,3,5,6,2,4,0,1]]
def val (s : List Nat) (i : Nat) := s[i]?.getD 99
def q (i y : Nat) := val (seed[i]?.getD []) y
def col (j : Nat) := seed.map fun r => val r j
def symb (j : Nat) := seed.map fun r => r.idxOf j
def invCount : List Nat → Nat
  | [] => 0
  | x::xs => (xs.filter (· < x)).length + invCount xs
def test8 (s : List Nat) (sign : Nat) :=
  s.length == 8 && (List.range 8).all (fun i => s.contains i) && invCount s % 2 == sign

theorem seedSigns :
    (seed.all (fun r => test8 r 0) &&
     (List.range 8).all (fun i => test8 (col i) 0 && test8 (symb i) 1)) = true := by
  decide +kernel

theorem seedCycles :
    (List.range 8).all (fun y => q 0 y == y &&
     (List.range 7).all (fun i => q (i+1) (q (i+1) y) != y)) = true := by
  decide +kernel

-- Code (x,y) as 8x+y. The 3-cycles trade shifts and seed rows separately.
def entry (h i v : Nat) : Nat :=
  let x := v/8
  let y := v%8
  let u := if 1 ≤ h ∧ h ≤ 3 ∧ i=0 ∧ y=0 then h%3+1 else h
  let j := if h=6 ∧ x=0 ∧ i<3 then (i+1)%3 else i
  (x+u)%7*8 + q j y

def rowOK (h i : Nat) : Bool :=
  (List.range 56).all fun v => entry h i (entry h i v) != v

theorem allSquares :
    (List.range 55).all (fun i => rowOK ((i+1)/8) ((i+1)%8)) = true := by
  decide +kernel

def a (v : Nat) := entry 1 0 (entry 4 0 (entry 4 0 (entry 4 0
  (entry 4 0 (entry 4 0 v)))))
-- Five shifts of four translate by -1. Two shifts of four translate by +1.
def b (v : Nat) := entry 4 0 (entry 4 0 (entry 6 0 v))
def comm (v : Nat) := if v=0 then 8 else if v=8 then 1 else if v=1 then 0 else v

theorem commutator :
    (List.range 56).all (fun v => a (b v) == comm (b (a v))) = true := by
  decide +kernel

theorem links :
    ((List.range 8).all (fun i => q i 0 == i && q i 1 == q 1 i) &&
      q 3 3 == 1 && q 3 4 == 7) = true := by decide +kernel
end Example

end S854

#print axioms S854.minority
#print axioms S854.coneBound
#print axioms S854.minorityCut
#print axioms S854.cutSide
#print axioms S854.signingSize
#print axioms S854.noSkew
#print axioms S854.edgePrice
#print axioms S854.hexFloor
#print axioms S854.firstCut
#print axioms S854.secondCut
#print axioms S854.thirdCut
#print axioms S854.parityKernel
#print axioms S854.finalCut
#print axioms S854.reduce
#print axioms S854.Trace.calc0
#print axioms S854.Trace.calc1
#print axioms S854.Trace.calc2
#print axioms S854.Trace.calc3
#print axioms S854.Trace.calc4
#print axioms S854.Trace.calc5
#print axioms S854.Trace.calc6
#print axioms S854.Trace.calc7
#print axioms S854.Trace.calc8
#print axioms S854.Trace.calc9
#print axioms S854.Trace.calc10
#print axioms S854.Trace.table
#print axioms S854.Trace.minimum
#print axioms S854.Trace.spectrum
#print axioms S854.lowSpectrum
#print axioms S854.switchPrice
#print axioms S854.midPrice
#print axioms S854.smallPrice
#print axioms S854.newWeights
#print axioms S854.rowSplit
#print axioms S854.correctionMass
#print axioms S854.phase
#print axioms S854.rowHigh
#print axioms S854.rowLow
#print axioms S854.separation
#print axioms S854.Example.seedSigns
#print axioms S854.Example.seedCycles
#print axioms S854.Example.allSquares
#print axioms S854.Example.commutator
#print axioms S854.Example.links

import Std

namespace Study402

def val (x : Bool) := if x then 1 else 0
theorem rectangle (a b : Bool) :
    (val a+val b)^2=val a+val b+2*val (a && b) ∧
    val (a ^^ b)+2*val (a && b)=val a+val b := by
  cases a <;> cases b <;> decide
theorem margins (d p r c : Nat) (h : d+2*p=1540*56)
    (u : r+2*p=86240) (v : c+2*p=86240) : r=c ∧ r=d ∧ p≤43120 := by omega
theorem global (d p s : Nat) (a : d+2*s=92625*86240)
    (b : s=15*p) : p≤266266000 ∧ d=30*(266266000-p) := by omega
theorem even : 28%2=0 := by decide
end Study402

namespace Study410

theorem unit (sumD total g : Nat) (h : 5*total=2*sumD) (a : sumD=30*g) :
    total=12*g := by omega
theorem constantZero (g P : Nat) (s : g+P=266266000)
    (e : 2*58094400≤12*g) : 9682400≤g ∧ P≤256583600 := by omega
theorem mixed (n u g : Nat) (c : 3250*1628≤5*n)
    (cost : 2*n+3*u≤12*g) : 1058200≤n ∧ 176367≤g := by omega
theorem force (P g n u : Nat) (hi : 266089634≤P) (sum : g+P=266266000)
    (budget : 2*n+3*u≤12*g) (lower : n>0 → 3250*1628≤5*n) :
    n=0 ∧ u≤4*g := by
  by_cases h : n>0
  · have := mixed n u g (lower h) budget
    omega
  · omega
end Study410

namespace Study413

theorem sameDirection (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem collision (a b c : Fin 3) (x : a ≠ 0) (y : b ≠ 0) (z : c ≠ 0) :
    a = b ∨ a = c ∨ b = c := by omega

theorem twoPaths {V : Type} (adj : V → V → Prop)
    (unique : ∀ x y u v, x ≠ y → adj x u → adj y u → adj x v → adj y v → u = v)
    (x y u v : V) (n : x ≠ y) (d : u ≠ v)
    (a : adj x u) (b : adj y u) (c : adj x v) (e : adj y v) : False :=
  d (unique x y u v n a b c e)

theorem gap (D p : Nat) (h : D + 2*p = 86240)
    (a : 0 < D → D < 72 → D = 54) (b : D ≠ 54) :
    (D = 0 ∧ p = 43120) ∨ (72 ≤ D ∧ p ≤ 43084) := by omega
end Study413

namespace Study416

theorem transfer (a b w D E : Nat) (h : a = w) (k : b = w)
    (i : D = 3*a) (j : E = 3*b) : D = E := by omega

theorem columns (c W s : Nat) (lo : 6 ≤ c) (no : c ≠ 6)
    (a : 3*c ≤ W) (b : W ≤ 4*c) (u : c = 7 → 6*s = W)
    (m : s = 4 → W < 4*c → False) : 8 ≤ c := by
  by_cases e : c = 7
  · have v := u e
    exact False.elim (m (by omega) (by omega))
  · omega

theorem narrow (c W s : Nat) (a : 8 ≤ c) (b : 3*c ≤ W)
    (lo : 6*s ≤ W) (hi : c ≤ 9 → W ≤ 8*s)
    (m : s = 4 → W < 4*c → False) : W = 24 ∨ 30 ≤ W := by
  by_cases e : W < 30
  · have v := hi (by omega)
    by_cases f : s = 4
    · exact False.elim (m f (by omega))
    · omega
  · omega

theorem star (W D n : Nat) (a : W = 24 ∨ 30 ≤ W) (b : D = 3*W)
    (c : W = 24 → 5 ≤ n) (d : n ≤ 3) : 90 ≤ D := by omega
end Study416

namespace Study417

theorem oneWay (N d m h y k : Nat) (a : 9 ≤ d)
    (b : 1 + 7*d + m + 2*h ≤ N) (c : 8 ≤ m+h+y) (i : y ≤ k) :
    72+h ≤ N+k := by omega

theorem reciprocal (N h k : Nat) (a : 72+h ≤ N+k) (b : 72+k ≤ N+h) :
    72 ≤ N ∧ (N = 72 → h = k) := by omega

theorem equality (d m h y : Nat) (a : 9 ≤ d)
    (b : 1 + 7*d + m + 2*h ≤ 72) (c : 8 ≤ m+h+y) (i : y ≤ h) :
    d = 9 ∧ m + 2*h = 8 ∧ y = h := by omega

theorem extra (d m h y k : Nat) (a : 9 ≤ d)
    (b : 1 + 7*d + m + 2*h + k ≤ 72) (c : 8 ≤ m+h+y) (i : y ≤ h) :
    k = 0 := by omega
end Study417

namespace Study418

theorem counts (a b : Nat) (h : a+b=7) (s : 3*a+4*b=24) :
    a=4 ∧ b=3 := by omega

theorem omitted (k w : Nat) (h : 3*k=6*3) (b : k+w=7) : w=1 := by omega

theorem collision (f : Fin 4 → Fin 3) (h : ∀ i, f i ≠ 0) :
    f 0 = f 1 ∨ f 0 = f 2 ∨ f 1 = f 2 := by
  have a := h 0
  have b := h 1
  have c := h 2
  omega

theorem edge (D m : Nat) (e : D = 6*m) (lo : 72 ≤ D) (no : D ≠ 72) :
    78 ≤ D := by omega

theorem incident (S triples : Nat) (e : S = 18 * triples) (lo : 8*78 ≤ S) :
    630 ≤ S := by omega
end Study418

namespace Study419

theorem budget (N L S sqInside inside outside paths : Nat)
    (a : N*N = N + sqInside + paths)
    (b : inside + outside = 57*N)
    (c : 2*outside + 2*N ≤ paths + 6500)
    (d : 49*N+15*S+2*inside ≤ sqInside + N + 13*L) :
    165*N + 15*S ≤ N*N + 6500 + 13*L := by omega

theorem charge (L S T : Nat) (a : 28*L ≤ 14*T) (b : T+7*L ≤ 9*S) : L ≤ S := by omega

theorem traceMod (k : Nat) (h : 29*k=48*48) : False := by omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem forbid (N : Nat) (a : 66 ≤ N) (b : N < 100) : N*N + 6500 < 165*N := by
  have aux : ∀ i : Fin 100, 66 ≤ i.val → i.val*i.val + 6500 < 165*i.val := by decide
  exact aux ⟨N,b⟩ a

theorem hundred (N L S : Nat) (a : 65 ≤ N)
    (b : 165*N + 15*S ≤ N*N + 6500 + 13*L) (c : N ≤ 100 → L ≤ S)
    (d : N = 65 → S = 0 → L = 0 → False) : 100 ≤ N := by
  by_cases h : N < 100
  · have u := c (by omega)
    by_cases k : N = 65
    · subst N
      exact False.elim (d rfl (by omega) (by omega))
    · have := forbid N (by omega) h
      omega
  · omega

theorem exterior (single double : Nat) (a : single+double=3150) (b : single+2*double=4900) :
    single=1400 ∧ double=1750 := by omega
end Study419

namespace Study420

theorem oddRoot (K q L n E g : Nat) (has : 1 ≤ K)
    (tree : 4*q+1 ≤ K) (area : 400 ≤ n+2*q)
    (pairs : 20*L + K ≤ K*K) (slots : 5*L ≤ 57*K)
    (degrees : 7*n+50*K ≤ 2*E+2*L)
    (base : 24*E ≤ 30*g) (bonus : 36*E ≤ 30*g+684*K) :
    1688 ≤ g := by
  by_cases a : K ≤ 4
  · have h := Nat.mul_le_mul_left K a
    omega
  by_cases b : K ≤ 65
  · have h := Nat.mul_le_mul_left K b
    omega
  · omega

theorem charge (N L S e B W : Nat) (a : 2*e+L = 8*N+S)
    (b : e ≤ B+7*L+9*S) (c : 72*e+126*L+6*B ≤ W) :
    288*N+36*S+90*L ≤ W ∧ 312*N+45*L ≤ W+15*S ∧
    5184*N+990*L ≤ 17*W := by omega

theorem component (N L S W g : Nat) (u : 100 ≤ N)
    (cost : W ≤ 30*g) (a : 312*N+45*L ≤ W+15*S)
    (b : 5184*N+990*L ≤ 17*W)
    (out : 165*N+15*S ≤ N*N+6500+13*L)
    (star : N = 100 → 630*N ≤ 2*W) : 1050 ≤ g := by
  by_cases b0 : N = 100
  · have := star b0
    omega
  by_cases b1 : N = 101
  · subst N
    omega
  by_cases b2 : N = 102
  · subst N
    omega
  by_cases b3 : N = 103
  · subst N
    omega
  · omega

theorem result (P g K : Nat) (balance : g+P=266266000)
    (odd : 1 ≤ K → 1688 ≤ g)
    (ev : K=0 → 0 < g → g ≤ 1049 → 1050 ≤ g) :
    (g=0 ∨ 1050 ≤ g) ∧ (P ≤ 266264950 ∨ P = 266266000) ∧
    (266264313 ≤ P → K = 0) := by
  by_cases a : 1 ≤ K
  · have := odd a
    omega
  · by_cases b : 0 < g ∧ g ≤ 1049
    · have := ev (by omega) b.1 b.2
      omega
    · omega
end Study420

namespace Assembly
structure OddData (K g : Nat) where
  q : Nat
  L : Nat
  n : Nat
  E : Nat
  tree : 4*q+1 ≤ K
  area : 400 ≤ n+2*q
  pairs : 20*L+K ≤ K*K
  slots : 5*L ≤ 57*K
  degrees : 7*n+50*K ≤ 2*E+2*L
  base : 24*E ≤ 30*g
  bonus : 36*E ≤ 30*g+684*K

structure ComponentData (g : Nat) where
  N : Nat
  L : Nat
  S : Nat
  T : Nat
  inside : Nat
  outside : Nat
  sqInside : Nat
  paths : Nat
  e : Nat
  B : Nat
  W : Nat
  start : 65 ≤ N
  pairs : N*N = N + sqInside + paths
  attached : inside + outside = 57*N
  convex : 2*outside + 2*N ≤ paths + 6500
  degrees : 49*N+15*S+2*inside ≤ sqInside + N + 13*L
  inj : N ≤ 100 → 28*L ≤ 14*T
  slots : T+7*L ≤ 9*S
  trace : N=65 → S=0 → L=0 → ∃ k : Nat, 29*k=48*48
  hand : 2*e+L = 8*N+S
  lower : e ≤ B+7*L+9*S
  edges : 72*e+126*L+6*B ≤ W
  cost : W ≤ 30*g
  stars : N=100 → ∃ A : Nat → Nat, (∀ i, i < 100 → 8*78 ≤ A i ∧ ∃ k, A i = 18*k) ∧
      ((List.range 100).map A).sum = 2*W

theorem addLast (xs : List Nat) (z : Nat) : (xs ++ [z]).sum = xs.sum + z := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_assoc]

theorem starSum (A : Nat → Nat) (m : Nat)
    (h : ∀ i, i < m → 8*78 ≤ A i ∧ ∃ k, A i = 18*k) :
    630*m ≤ ((List.range m).map A).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    have p := ih (fun i hi => h i (by omega))
    obtain ⟨a, k, b⟩ := h m (by omega)
    have w := Study418.incident (A m) k b a
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, addLast]
    omega

theorem evenComponent (g : Nat) (x : ComponentData g) : 1050 ≤ g := by
  have b := Study419.budget x.N x.L x.S x.sqInside x.inside x.outside x.paths
    x.pairs x.attached x.convex x.degrees
  have u := Study419.hundred x.N x.L x.S x.start b
    (fun h => Study419.charge x.L x.S x.T (x.inj h) x.slots)
    (by
      intro e s l
      obtain ⟨k,h⟩ := x.trace e s l
      exact Study419.traceMod k h)
  obtain ⟨_,v,w⟩ := Study420.charge x.N x.L x.S x.e x.B x.W x.hand x.lower x.edges
  apply Study420.component x.N x.L x.S x.W g u x.cost v w b
  intro eq
  obtain ⟨A,h,t⟩ := x.stars eq
  have f := starSum A 100 h
  omega

theorem joint (P K sumD sumP n₀ u : Nat)
    (rect : sumD+2*sumP = 92625*86240) (copies : sumP = 15*P)
    (odd : 0 < K → OddData K (266266000-P))
    (bits : K=0 → 2*n₀+3*u ≤ 12*(266266000-P))
    (mix : K=0 → 0<n₀ → 3250*1628 ≤ 5*n₀)
    (component : K=0 → n₀=0 → 0<sumD → ComponentData (266266000-P)) :
    (266266000-P=0 ∨ 1050 ≤ 266266000-P) ∧
    (P ≤ 266264950 ∨ P = 266266000) ∧ (266264313 ≤ P → K=0) := by
  obtain ⟨bound,eq⟩ := Study402.global sumD P sumP rect copies
  apply Study420.result P (266266000-P) K (by omega)
  · intro k
    let x := odd k
    exact Study420.oddRoot K x.q x.L x.n x.E _ k x.tree x.area x.pairs x.slots
      x.degrees x.base x.bonus
  · intro h pos hi
    have hz := (Study410.force P (266266000-P) n₀ u (by omega) (by omega)
      (bits h) (mix h)).1
    exact evenComponent _ (component h hz (by omega))

#print axioms starSum
#print axioms evenComponent
#print axioms joint
end Assembly

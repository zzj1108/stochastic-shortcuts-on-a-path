import Std
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Residue
variable {V W : Type}
def S (l : List V) (f : V → Int) := (l.map f).sum
theorem add (l : List V) (f g : V → Int) :
    S l (fun i => f i + g i) = S l f + S l g := by
  induction l with
  | nil => simp [S]
  | cons i l ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem sub (l : List V) (f g : V → Int) :
    S l (fun i => f i - g i) = S l f - S l g := by
  induction l with
  | nil => simp [S]
  | cons i l ih => simp only [S,List.map_cons,List.sum_cons] at *; omega
theorem scale (l : List V) (a : Int) (f : V → Int) :
    S l (fun i => a * f i) = a * S l f := by
  induction l with
  | nil => simp [S]
  | cons i l ih => simp only [S,List.map_cons,List.sum_cons] at *; rw [Int.mul_add,ih]
theorem right (l : List V) (f : V → Int) (a : Int) :
    S l (fun i => f i * a) = S l f * a := by
  simp only [Int.mul_comm _ a,scale]
theorem swap (l : List V) (r : List W) (f : V → W → Int) :
    S l (fun i => S r (f i)) = S r (fun j => S l (fun i => f i j)) := by
  induction l with
  | nil =>
    have h : S r (fun _ => 0) = 0 := by
      induction r with
      | nil => rfl
      | cons i r ih => simpa [S] using ih
    exact h.symm
  | cons i l ih =>
    change S r (f i) + S l (fun i => S r (f i)) =
      S r (fun j => f i j + S l (fun i => f i j))
    rw [add, ih]
theorem mono (l : List V) (f g : V → Int) (h : ∀ i ∈ l, f i ≤ g i) :
    S l f ≤ S l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    exact Int.add_le_add (h i (by simp)) (ih (fun x hx => h x (by simp [hx])))
theorem constant (l : List V) (a : Int) : S l (fun _ => a) = (l.length:Int)*a := by
  induction l with
  | nil => simp [S]
  | cons i l ih =>
    change a+S l (fun _ => a) = _
    rw [ih,List.length_cons,Int.natCast_add,Int.add_mul]; simp [Int.add_comm]
theorem nn (l : List V) (f : V → Int) (h : ∀ i ∈ l, 0 ≤ f i) : 0 ≤ S l f := by
  have := mono l (fun _ => 0) f h
  simpa [constant] using this
theorem term (l : List V) (f : V → Int) (h : ∀ i ∈ l, 0 ≤ f i)
    (i : V) (hi : i ∈ l) : f i ≤ S l f := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    have u := h a (by simp)
    have v : ∀ x ∈ l, 0 ≤ f x := fun x hx => h x (by simp [hx])
    change f i ≤ f a + S l f
    rcases List.mem_cons.mp hi with he | he
    · rw [he]; have := nn l f v; omega
    · have := ih v he; omega
def bit (p : Prop) [Decidable p] : Int := if p then 1 else 0
open scoped Classical
noncomputable section
def eqI (i j : V) : Int := if i=j then 1 else 0
structure Universe (V : Type) where
  ls : List V
  all : ∀ i, i ∈ ls
  distinct : ls.Nodup
theorem deltaAux (l : List V) (n : l.Nodup) (x : V) (f : V → Int) :
    S l (fun i => eqI x i * f i) = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp [S]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    change eqI x i*f i + S l (fun j => eqI x j*f j) = _
    rw [ih b]
    by_cases e : x=i
    · subst x; simp [eqI,a]
    · simp [eqI,e]
theorem delta (u : Universe V) (i : V) (f : V → Int) :
    S u.ls (fun j => eqI i j * f j) = f i := by
  simpa [u.all i] using deltaAux u.ls u.distinct i f
def prod (u : Universe V) (A B : V → V → Int) (i j : V) :=
  S u.ls (fun k => A i k * B k j)
theorem assoc (u : Universe V) (A B C : V → V → Int) (i j : V) :
    prod u (prod u A B) C i j = prod u A (prod u B C) i j := by
  unfold prod
  simp only [← right, ← scale,Int.mul_assoc]
  rw [swap]
variable {P : Type}
structure Probe (V P : Type) where
  u : Universe V
  p : Universe P
  X : V → P → Int
  Q : V → V → Int
  C : V → P → Int
  xb : ∀ i x, X i x=0 ∨ X i x=1
  qb : ∀ i j, Q i j=0 ∨ Q i j=1
  cb : ∀ i x, C i x=0 ∨ C i x=1
  weight : ∀ i, S p.ls (X i)=8
  contact : ∀ i, S p.ls (C i)=64
  linear : ∀ i j, i ≠ j → S p.ls (fun x => X i x * X j x) ≤ 1
  separate : ∀ i j, C i ≠ C j →
    S p.ls (fun x => C i x * C j x) ≤ 15
  identity : ∀ i x, S u.ls (fun j => Q i j * X j x) = 1 - C i x
namespace Probe
variable (g : Probe V P)
def loss (i j : V) (k : V) := g.Q i k * (1 - g.Q j k)
def dist (i j : V) := S g.u.ls (g.loss i j)
def dot (f h : P → Int) := S g.p.ls (fun x => f x*h x)
theorem price (i j : V) (a : P → Int) (bits : ∀ x, a x=0 ∨ a x=1) :
    g.dot a (fun x => g.C j x-g.C i x) ≤
      S g.u.ls (fun k => g.loss i j k * g.dot a (g.X k)) := by
  have h : ∀ x, g.C j x-g.C i x =
      S g.u.ls (fun k => (g.Q i k-g.Q j k)*g.X k x) := by
    intro x
    simp only [Int.sub_mul,sub,g.identity];omega
  unfold dot
  simp only [h,← scale]
  rw [swap]
  apply mono
  intro k _
  apply mono
  intro x _
  change a x*((g.Q i k-g.Q j k)*g.X k x) ≤
    (g.Q i k*(1-g.Q j k))*(a x*g.X k x)
  rcases bits x with b|b <;> rcases g.qb i k with c|c <;>
    rcases g.qb j k with d|d <;> rcases g.xb k x with e|e <;> simp [b,c,d,e]
theorem diff (i j : V) (e : g.C j ≠ g.C i) : 7 ≤ g.dist i j := by
  have t := g.price i j (g.C j) (g.cb j)
  have low : g.dot (g.C j) (fun x => g.C j x-g.C i x) ≥ 49 := by
    unfold dot
    simp only [Int.mul_sub,sub]
    have q : (fun x => g.C j x*g.C j x) = g.C j := by
      funext x; rcases g.cb j x with r|r <;> simp [r]
    rw [q,g.contact]
    have := g.separate j i e
    omega
  have a := mono g.u.ls (fun k => g.loss i j k * g.dot (g.C j) (g.X k))
      (fun k => g.loss i j k * 8) (by
    intro k _
    have d : g.dot (g.C j) (g.X k) ≤ 8 := by
      rw [← g.weight k]
      apply mono
      intro x _
      rcases g.cb j x with b|b <;> rcases g.xb k x with c|c <;> simp [b,c]
    unfold loss
    rcases g.qb i k with b|b <;> rcases g.qb j k with c|c <;> simp [b,c,d])
  rw [right] at a
  unfold dist
  omega
theorem equalCase (i j v : V) (e : g.C j = g.C i)
    (vi : g.Q i v = 1) (vj : g.Q j v = 0) : 8 ≤ g.dist j i := by
  have lower : 8 ≤ S g.u.ls (fun k => g.loss i j k * g.dot (g.X v) (g.X k)) := by
    have h := term g.u.ls (fun k => g.loss i j k * g.dot (g.X v) (g.X k)) (by
      intro k _
      apply Int.mul_nonneg
      · unfold loss;rcases g.qb i k with a|a <;> rcases g.qb j k with b|b <;> simp [a,b]
      · apply nn;intro x _
        rcases g.xb v x with a|a <;> rcases g.xb k x with b|b <;> simp [a,b])
      v (g.u.all v)
    have d : g.dot (g.X v) (g.X v)=8 := by
      rw [← g.weight v]
      apply congrArg (S g.p.ls);funext x
      rcases g.xb v x with a|a <;> simp [a]
    simpa [loss,vi,vj,d] using h
  have eq : (fun k => g.loss i j k - g.loss j i k) = fun k => g.Q i k-g.Q j k := by
    funext k; unfold loss
    rcases g.qb i k with a|a <;> rcases g.qb j k with b|b <;> simp [a,b]
  have z : S g.u.ls (fun k => (g.loss i j k-g.loss j i k)*g.dot (g.X v) (g.X k)) = 0 := by
    have t : ∀ k, g.loss i j k-g.loss j i k = g.Q i k-g.Q j k := fun k => congrFun eq k
    simp only [t]
    unfold dot
    simp only [← scale]
    rw [swap]
    have z1 : ∀ x, S g.u.ls (fun k => (g.Q i k-g.Q j k)*(g.X v x*g.X k x))=0 := by
      intro x
      simp only [← Int.mul_assoc,Int.sub_mul,sub]
      have z2 : ∀ y, S g.u.ls (fun k => g.Q y k*g.X v x*g.X k x) =
          g.X v x * (1-g.C y x) := by
        intro y
        rw [← g.identity,← scale]
        apply congrArg (S g.u.ls);funext k;ac_rfl
      rw [z2,z2,e];omega
    simp only [z1,constant,Int.mul_zero]
  simp only [Int.sub_mul,sub] at z
  have a := mono g.u.ls (fun k => g.loss j i k*g.dot (g.X v) (g.X k)) (g.loss j i) (by
    intro k _
    by_cases t : v=k
    · subst k; simp [loss,vj]
    · have d : g.dot (g.X v) (g.X k) ≤ 1 := g.linear _ _ t
      unfold loss;rcases g.qb j k with b|b <;> rcases g.qb i k with c|c <;> simp [b,c,d])
  unfold dist; omega
def overlap (i j : V) := S g.u.ls (fun k => g.Q i k*g.Q j k)
theorem split (i j : V) (m : S g.u.ls (g.Q i)=48) :
    g.dist i j + g.overlap i j = 48 := by
  unfold dist loss overlap
  simp only [Int.mul_sub,Int.mul_one,sub,m];omega
theorem gap (i j : V) (m : S g.u.ls (g.Q i)=48)
    (n : S g.u.ls (g.Q j)=48) (d : g.Q i ≠ g.Q j) :
    g.overlap i j ≤ 41 ∧ (g.C j=g.C i → g.overlap i j ≤ 40) := by
  have e := g.split i j m
  have f := g.split j i n
  have u : g.overlap j i=g.overlap i j := by unfold overlap;simp only [Int.mul_comm]
  by_cases h : g.C j = g.C i
  · have a : ∃ v, g.Q i v ≠ g.Q j v := by
      apply Classical.byContradiction
      intro no
      exact d (funext fun v => Classical.byContradiction fun ne => no ⟨v,ne⟩)
    obtain ⟨v,w⟩ := a
    have := g.qb i v
    have := g.qb j v
    by_cases b : g.Q i v=1
    · have := g.equalCase i j v h b (by omega);omega
    · have := g.equalCase j i v h.symm (by omega) (by omega);omega
  · have := g.diff i j h
    exact ⟨by omega,fun r => False.elim (h r)⟩
theorem test (m : ∀ i, S g.u.ls (g.Q i)=48) (sy : ∀ i j, g.Q i j=g.Q j i) :
    (∀ i j k, g.Q i j=1 → g.Q j k=1 → g.Q i k=1) ↔
    (∀ i j, g.Q i j=1 → 42 ≤ g.overlap i j) := by
  constructor
  · intro t i j e
    have f : g.dist i j = 0 := by
      have a : g.loss i j = fun _ => 0 := by
        funext k;unfold loss
        rcases g.qb i k with b|b
        · simp [b]
        · simp [t j i k (by rw [sy];exact e) b]
      unfold dist;rw [a,constant];omega
    have := g.split i j (m i);omega
  · intro t i j k e r
    have q : g.Q i=g.Q j := by
      apply Classical.byContradiction
      intro n
      have := (g.gap i j (m i) (m j) n).1
      have := t i j e
      omega
    rw [q];exact r
end Probe
#print axioms Probe.gap
#print axioms Probe.test

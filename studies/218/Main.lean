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
theorem extSum (u : Universe V) (f g : V → Int) (h : ∀ i, f i ≤ g i)
    (e : S u.ls f = S u.ls g) : f=g := by
  funext x
  have w := term u.ls (fun i => g i-f i)
    (by intro i _; change 0 ≤ g i-f i;have := h i;omega) x (u.all x)
  rw [sub] at w
  change g x-f x ≤ _ at w
  have := h x
  omega
theorem deltaOne (u : Universe V) (x : V) : S u.ls (eqI x)=1 := by
  simpa only [Int.mul_one] using delta u x (fun _ => 1)
structure Diagnostic (V : Type) where
  u : Universe V
  Q : V → V → Int
  reg : ∀ i, S u.ls (Q i)=48
  sy : ∀ i j, Q i j=Q j i
  bits : ∀ i j, Q i j=0 ∨ Q i j=1
  diag : ∀ i, Q i i=1
  gap : ∀ i j, Q i ≠ Q j → S u.ls (fun k => Q i k*Q j k) ≤ 41
namespace Diagnostic
variable (g : Diagnostic V)
def overlap (i j : V) := S g.u.ls (fun k => g.Q i k*g.Q j k)
def active (i : V) := ∃ j, g.Q i j=1 ∧ g.Q i ≠ g.Q j
def cost (i : V) := S g.u.ls (fun j => g.Q i j*(48-g.overlap i j))
theorem same (i j : V) (h : g.Q i = g.Q j) : g.overlap i j=48 := by
  unfold overlap
  rw [h,← g.reg j]
  apply congrArg (S g.u.ls);funext k
  rcases g.bits j k with a|a <;> simp [a]
theorem loss (i j : V) (e : g.Q i j=1) (h : g.Q i ≠ g.Q j) :
    56 ≤ g.cost i := by
  let b := fun k => if g.Q i=g.Q k then (1:Int) else 0
  have a : ∀ k, b k ≤ g.Q i k*g.Q j k-eqI j k := by
    intro k
    by_cases r : j=k
    · subst k
      simp [b,h,eqI,g.diag,e]
    by_cases t : g.Q i=g.Q k
    · have y : g.Q j k=1 := by rw [g.sy j k,← t];exact e
      have z : g.Q i k=1 := by rw [t]; exact g.diag k
      simp [b,eqI,r,t,y,z]
    · simp only [b,eqI,if_neg r,if_neg t]
      rcases g.bits i k with c|c <;> rcases g.bits j k with d|d <;> simp [c,d]
  have u := mono g.u.ls b _ (fun k _ => a k)
  rw [sub,deltaOne] at u
  have := g.gap i j h
  have bound : S g.u.ls b ≤ 40 := by omega
  have d := mono g.u.ls (fun k => 7*(g.Q i k-b k))
    (fun k => g.Q i k*(48-g.overlap i k)) (by
      intro k _
      change 7*(g.Q i k-b k) ≤ g.Q i k*(48-g.overlap i k)
      by_cases v : g.Q i=g.Q k
      · rw [g.same _ _ v]
        have c : b k=1 := if_pos v
        rw [c];have := g.bits i k;omega
      · have c : b k=0 := if_neg v
        have l : g.overlap i k ≤ 41 := g.gap _ _ v
        rcases g.bits i k with r|r <;> rw [r,c] <;> omega)
  rw [scale,sub,g.reg] at d
  unfold cost;omega
theorem total :
    56*S g.u.ls (fun i => if g.active i then 1 else 0) ≤
      (g.u.ls.length:Int)*2304 - S g.u.ls (fun i => prod g.u (prod g.u g.Q g.Q) g.Q i i) := by
  have d := mono g.u.ls (fun i => 56*(if g.active i then (1:Int) else 0)) g.cost (by
    intro i _
    by_cases t : g.active i
    · simp only [if_pos t,Int.mul_one]
      obtain ⟨j,e,n⟩ := t;exact g.loss _ _ e n
    · simp only [if_neg t,Int.mul_zero]
      apply nn;intro j _
      change 0≤g.Q i j*(48-g.overlap i j)
      rcases g.bits i j with a|a
      · simp [a]
      · have b : g.Q i=g.Q j := Classical.byContradiction fun ne => t ⟨j,a,ne⟩
        rw [g.same _ _ b];omega)
  have e : g.cost = fun i => 2304-prod g.u (prod g.u g.Q g.Q) g.Q i i := by
    funext i; unfold cost
    simp only [Int.mul_sub,sub,right,g.reg]
    have r : (fun j => g.Q i j*g.overlap i j) =
        fun j => prod g.u g.Q g.Q i j*g.Q j i := by
      funext j
      have m : g.overlap i j=prod g.u g.Q g.Q i j := by
        unfold overlap prod;apply congrArg (S g.u.ls);funext k;rw [g.sy j k]
      rw [m,g.sy j i,Int.mul_comm]
    rw [r];rfl
  rw [scale,e,sub,constant] at d
  exact d
end Diagnostic
#print axioms Diagnostic.total
namespace Diagnostic
variable (g : Diagnostic V)
theorem threshold (h : 96 ≤ S g.u.ls (fun i => if g.active i then 1 else 0))
    (n : g.u.ls.length=2352) :
    S g.u.ls (fun i => prod g.u (prod g.u g.Q g.Q) g.Q i i) ≤ 2352*2304-5376 := by
  have t := g.total
  rw [n] at t
  omega
theorem distance (e : Int) (a b : Int)
    (bounds : 8≤a ∧ a≤47 ∧ 8≤b ∧ b≤47 ∧ 55≤a+b)
    (h : e=a+b) : 376*e ≤ 55*(a*b) := by
  have t := Int.mul_nonneg (show 0≤a-8 by omega) (show 0≤b-8 by omega)
  have u := Int.mul_nonneg (show 0≤47-a by omega) (show 0≤47-b by omega)
  simp only [Int.sub_mul,Int.mul_sub] at t u
  omega
end Diagnostic
#print axioms Diagnostic.threshold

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
theorem pick (u : Universe V) (f : V → Int) (b : ∀ x, f x=0 ∨ f x=1)
    (h : 0 < S u.ls f) : ∃ x, f x=1 := by
  apply Classical.byContradiction
  intro n
  have e : f = fun _ => 0 := by
    funext x; exact (b x).resolve_right (fun hx => n ⟨x,hx⟩)
  rw [e,constant] at h
  omega
theorem two (u : Universe V) (f : V → Int) (b : ∀ x, f x=0 ∨ f x=1)
    (h : 1 < S u.ls f) : ∃ x y, x ≠ y ∧ f x=1 ∧ f y=1 := by
  obtain ⟨x,hx⟩ := pick u f b (by omega)
  apply Classical.byContradiction
  intro n
  have le : ∀ i, f i ≤ eqI x i := by
    intro i
    by_cases e : x=i
    · subst i; simp [eqI,hx]
    · have t := (b i).resolve_right (fun hi => n ⟨x,i,e,hx,hi⟩)
      simp [eqI,e,t]
  have a := mono u.ls f (eqI x) (fun i _ => le i)
  rw [deltaOne] at a
  omega
theorem atLeastTwo (u : Universe V) (f : V → Int) (h : ∀ x, 0≤f x)
    (i j : V) (d : i ≠ j) (a : f i=1) (b : f j=1) : 2≤S u.ls f := by
  have t := mono u.ls (fun k => eqI i k + eqI j k) f (by
    intro k _
    by_cases e : i=k
    · subst k; simp [eqI,a,Ne.symm d]
    by_cases l : j=k
    · subst k; simp [eqI,d,b]
    simp [eqI,e,l,h k])
  rw [add,deltaOne,deltaOne] at t
  exact t

variable {P L D : Type}
structure Planes (P L D : Type) where
  pts : Universe P
  q : Int
  order : 2≤q
  line : L → P → Int
  plane : D → P → Int
  lb : ∀ l x, line l x=0 ∨ line l x=1
  pb : ∀ d x, plane d x=0 ∨ plane d x=1
  size : ∀ l, S pts.ls (line l)=q+1
  through : ∀ i j, i ≠ j → ∃ d, plane d i=1 ∧ plane d j=1
  join : ∀ x y : P, x ≠ y → ∃ l, ∀ z, (∀ d, plane d x=1 → plane d y=1 →
      plane d z=1) → line l z=1
  sectionSize : ∀ l d, ∃ k : Int, S pts.ls (fun x => line l x * plane d x) = 1+q*k
  unique : ∀ a b, line a=line b → a=b
namespace Planes
variable (p : Planes P L D)
def word (f : P → Int) :=
  (∀ x, f x=0 ∨ f x=1) ∧ ∀ d, ∃ k : Int,
    S p.pts.ls (fun x => f x * p.plane d x) = 1+p.q*k
theorem classify (f : P → Int) (w : p.word f) (small : S p.pts.ls f ≤ p.q+1)
    (large : 1<S p.pts.ls f) : ∃ l, f=p.line l ∧ ∀ m, f=p.line m → m=l := by
  obtain ⟨i,j,ne,a,b⟩ := two p.pts f w.1 large
  have eqWeight : S p.pts.ls f = p.q+1 := by
    obtain ⟨d,u,v⟩ := p.through i j ne
    let g := fun x => f x * p.plane d x
    have bits : ∀ x, (g x=0 ∨ g x=1) ∧ g x≤f x := by
      intro x
      unfold g
      rcases w.1 x with hx|hx <;> rcases p.pb d x with k|k <;> simp [hx,k]
    have high := atLeastTwo p.pts g (by intro x;have := (bits x).1;omega)
      i j ne (by simp [g,u,a]) (by simp [g,v,b])
    obtain ⟨k,e⟩ := w.2 d
    change S p.pts.ls g = _ at e
    have kp : 1≤k := by
      apply Classical.byContradiction
      intro hk
      have h := Int.mul_le_mul_of_nonneg_left (show k≤0 by omega)
        (show 0≤p.q by have := p.order; omega)
      omega
    have vv := Int.mul_le_mul_of_nonneg_left kp (show 0≤p.q by have := p.order; omega)
    have lt := mono p.pts.ls g f (fun x _ => (bits x).2)
    omega
  obtain ⟨l,t⟩ := p.join i j ne
  have le : ∀ z, f z≤p.line l z := by
    intro z
    rcases w.1 z with hz|hz
    · have := p.lb l z; omega
    have c : p.line l z=1 := by
      apply t
      intro d u v
      let g := fun x => f x * p.plane d x
      have bits : ∀ x, (g x=0 ∨ g x=1) ∧ g x≤f x := by
        intro x
        unfold g
        rcases w.1 x with hx|hx <;> rcases p.pb d x with k|k <;> simp [hx,k]
      have high := atLeastTwo p.pts g (by intro x;have := (bits x).1;omega)
        i j ne (by simp [g,u,a]) (by simp [g,v,b])
      obtain ⟨k,e⟩ := w.2 d
      change S p.pts.ls g = _ at e
      have kp : 1≤k := by
        apply Classical.byContradiction
        intro hk
        have h := Int.mul_le_mul_of_nonneg_left (show k≤0 by omega)
          (show 0≤p.q by have := p.order; omega)
        omega
      have vv := Int.mul_le_mul_of_nonneg_left kp (show 0≤p.q by have := p.order; omega)
      have lt := mono p.pts.ls g f (fun x _ => (bits x).2)
      have eq := extSum p.pts g f (fun x => (bits x).2) (by omega)
      have lz := congrFun eq z
      simpa [g,hz] using lz
    omega
  have h := mono p.pts.ls f (p.line l) (fun x _ => le x)
  have t1 := p.size l
  have e := extSum p.pts f (p.line l) le (by omega)
  exact ⟨l,e,fun m a => p.unique _ _ (a.symm.trans e)⟩
end Planes
#print axioms Planes.classify
namespace Planes
variable (p : Planes P L D)
theorem remainder (l : List L) (holes : P → Int)
    (binary : ∀ a, holes a=0 ∨ holes a=1)
    (cover : ∀ a, holes a = 1 - S l (fun i => p.line i a))
    (planeCount : ∀ d, S p.pts.ls (p.plane d) = (l.length:Int)+1+p.q) :
    p.word holes := by
  refine ⟨binary,?_⟩
  intro d
  have aux : ∀ j : List L, ∃ k : Int,
      S j (fun i => S p.pts.ls (fun a => p.line i a*p.plane d a)) =
      (j.length:Int)+p.q*k := by
    intro j
    induction j with
    | nil => exact ⟨0,by simp [S]⟩
    | cons i j ih =>
      obtain ⟨k,h⟩ := ih
      obtain ⟨r,e⟩ := p.sectionSize i d
      refine ⟨r+k,?_⟩
      change S p.pts.ls (fun a => p.line i a*p.plane d a) +
        S j (fun x => S p.pts.ls (fun a => p.line x a*p.plane d a)) = _
      rw [h,e,Int.mul_add,List.length_cons]; omega
  obtain ⟨k,h⟩ := aux l
  refine ⟨1-k,?_⟩
  simp only [cover,Int.sub_mul,Int.one_mul,sub,← right]
  rw [swap p.pts.ls l, h,planeCount, Int.mul_sub]
  omega
end Planes
#print axioms Planes.remainder

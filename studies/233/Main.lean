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

structure Boundary (V W : Type) where
  lines : Universe V
  points : Universe W
  C : V → W → Int
  binary : ∀ i w, C i w=0 ∨ C i w=1
namespace Boundary
variable (p : Boundary V W)
abbrev Matrix (V : Type) := V → V → Int
structure Full (A : Matrix V) : Prop where
  bitA : ∀ i j, A i j=0 ∨ A i j=1
  sym : ∀ i j, A i j=A j i
  zero : ∀ i, A i i=0
  regular : ∀ i, S p.lines.ls (A i)=49
  spread : ∀ i w, p.C i w+S p.lines.ls (fun j => A i j*p.C j w)=1
  path : ∀ i j, S p.lines.ls (fun k => A i k*A j k)+A i j+
    S p.points.ls (fun w => p.C i w*p.C j w)=56*eqI i j+1
end Boundary
namespace Grid
abbrev I := Fin 64
def ids : Universe I where
  ls := List.ofFn (fun i => i)
  all i := List.mem_ofFn.mpr ⟨i,rfl⟩
  distinct := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h;rw [List.getElem_ofFn,List.getElem_ofFn]
    intro e;have := congrArg Fin.val e;dsimp only at this;omega
abbrev Mat := I → I → Int
def om := fun (i : I) => i.val/8
def ht := fun (i : I) => i.val%8
def H (i j : I) := eqI (om i) (om j)+eqI (ht i) (ht j)
structure Net (R : Mat) : Prop where
  bit : ∀ i j, R i j=0 ∨ R i j=1
  sym : ∀ i j, R i j=R j i
  zero : ∀ i, R i i=0
  deg : ∀ i, S ids.ls (R i)=7
  path : ∀ i j, S ids.ls (fun k => R i k*R k j)+R i j+H i j=8*eqI i j+1
  spread : ∀ i j, S ids.ls (fun k => R i k*H k j)=2-H i j
variable {R : Mat} (h : Net R)
include h
theorem tri (i j k : I) (a : R i j=1) (b : R j k=1) (c : R k i=1) : False := by
  have d := term ids.ls (fun l => R i l*R l k) (by
    intro l _;rcases h.bit i l with x|x <;> rcases h.bit l k with y|y <;> simp [x,y]) j (ids.all j)
  have n : i≠k := by intro e;subst k;rw [h.zero] at c;contradiction
  have t := h.path i k;rw [h.sym i k,c,show eqI i k=0 from if_neg n] at t
  have u : 0≤H i k := by unfold H eqI;split <;> split <;> omega
  dsimp only at d;rw [a,b] at d;omega
def walk (R : Mat) (i j k l m : I) := R i j*(R j k*(R k l*(R l m*R m i)))
def total (f : I → I → I → I → I → Int) :=
  S ids.ls (fun i => S ids.ls (fun j => S ids.ls (fun k =>
    S ids.ls (fun l => S ids.ls (fun m => f i j k l m)))))
def turn (f : I → I → I → I → I → Int) := fun i j k l m => f j k l m i
omit h in
theorem rotate (f : I → I → I → I → I → Int) : total (turn f)=total f := by
  unfold total turn;rw [swap];congr 1;funext i
  rw [swap];congr 1;funext j;rw [swap];congr 1;funext k;rw [swap]
def first (R : Mat) (i j k l m : I) :=
  if i<j ∧ i<k ∧ i<l ∧ i<m then walk R i j k l m else 0
omit h in
theorem rot (R : Mat) (i j k l m : I) : walk R i j k l m=walk R j k l m i := by
  unfold walk;rw [Int.mul_comm (R i j)];simp only [Int.mul_assoc]
theorem separated (i j k l m : I) (z : walk R i j k l m≠0) : i≠j ∧ i≠k := by
  constructor
  · intro e;subst j;simp [walk,h.zero] at z
  · intro e;subst k
    have a := (h.bit i l).resolve_left (by intro a;simp [walk,a] at z)
    have b := (h.bit l m).resolve_left (by intro a;simp [walk,a] at z)
    have c := (h.bit m i).resolve_left (by intro a;simp [walk,a] at z)
    exact tri h i l m a b c
theorem markOnce (i j k l m : I) :
    walk R i j k l m=first R i j k l m+first R j k l m i+first R k l m i j+
      first R l m i j k+first R m i j k l := by
  unfold first
  rw [← rot R l m i j k,← rot R k l m i j,← rot R j k l m i,← rot R i j k l m]
  by_cases z : walk R i j k l m=0
  · simp [z]
  have a := separated h i j k l m z
  rw [rot] at z;have b := separated h j k l m i z
  rw [rot] at z;have c := separated h k l m i j z
  rw [rot] at z;have d := separated h l m i j k z
  rw [rot] at z;have e := separated h m i j k l z
  clear z;rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩;rcases c with ⟨c1,c2⟩
  rcases d with ⟨d1,d2⟩;rcases e with ⟨e1,e2⟩
  let n0 := i.val
  let n1 := min n0 j.val
  let n2 := min n1 k.val
  let n3 := min n2 l.val
  let n4 := min n3 m.val
  have win : n4=i.val ∨ n4=j.val ∨ n4=k.val ∨ n4=l.val ∨ n4=m.val := by
    unfold n4 n3 n2 n1 n0;omega
  have lei : n4≤i.val := by unfold n4 n3 n2 n1 n0;omega
  have lej : n4≤j.val := by unfold n4 n3 n2 n1 n0;omega
  have lek : n4≤k.val := by unfold n4 n3 n2 n1 n0;omega
  have lel : n4≤l.val := by unfold n4 n3 n2 n1 n0;omega
  have lem : n4≤m.val := by unfold n4 n3 n2 n1 n0;omega
  simp only [Fin.lt_def,Ne,Fin.ext_iff] at a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 ⊢
  rcases win with w|w|w|w|w
  · have uj : i.val<j.val := by omega
    have uk : i.val<k.val := by omega
    have ul : i.val<l.val := by omega
    have um : i.val<m.val := by omega
    rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];omega
  · have ui : j.val<i.val := by omega
    have uk : j.val<k.val := by omega
    have ul : j.val<l.val := by omega
    have um : j.val<m.val := by omega
    rw [if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];omega
  · have ui : k.val<i.val := by omega
    have uj : k.val<j.val := by omega
    have ul : k.val<l.val := by omega
    have um : k.val<m.val := by omega
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega)];omega
  · have ui : l.val<i.val := by omega
    have uj : l.val<j.val := by omega
    have uk : l.val<k.val := by omega
    have um : l.val<m.val := by omega
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega)];omega
  · have ui : m.val<i.val := by omega
    have uj : m.val<j.val := by omega
    have uk : m.val<k.val := by omega
    have ul : m.val<l.val := by omega
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)];omega
theorem byFive : ∃ t : Int, total (walk R)=5*t := by
  let f := first R
  have e : walk R=(fun i j k l m => f i j k l m+turn f i j k l m+
      turn (turn f) i j k l m+turn (turn (turn f)) i j k l m+
      turn (turn (turn (turn f))) i j k l m) := by
    funext i j k l m;exact markOnce h i j k l m
  refine ⟨total f,?_⟩
  rw [e];unfold total;simp only [add]
  change total f+total (turn f)+total (turn (turn f))+total (turn (turn (turn f)))+
    total (turn (turn (turn (turn f))))=5*total f
  simp only [rotate];omega
def step (R X : Mat) : Mat := prod ids R X
theorem expand (a b c d : Int) (i j : I) :
    step R (fun k l => a*eqI k l+b*R k l+c+d*H k l) i j=
    a*R i j+b*(8*eqI i j+1-R i j-H i j)+7*c+d*(2-H i j) := by
  have e : S ids.ls (fun k => R i k*eqI k j)=R i j := by
    have s : ∀ k, R i k*eqI k j=eqI j k*R i k := by
      intro k;by_cases z : k=j
      · subst k;simp [eqI]
      · simp [eqI,z,Ne.symm z]
    simp only [s,delta]
  have t := h.path i j
  have y : S ids.ls (fun k => R i k*R k j)=8*eqI i j+1-R i j-H i j := by omega
  unfold step prod
  simp only [Int.mul_add,add,Int.mul_left_comm (R i _) a,Int.mul_left_comm (R i _) b,
    Int.mul_left_comm (R i _) d,scale,e,y,right,h.deg,h.spread]
theorem fourth :
    step R (step R (step R R))=(fun i j => 72*eqI i j+(-17)*R i j+41+(-11)*H i j) := by
  have two : step R R=(fun i j => 8*eqI i j+(-1)*R i j+1+(-1)*H i j) := by
    funext i j;have := h.path i j;unfold step prod;omega
  have three : step R (step R R)=(fun i j => (-8)*eqI i j+9*R i j+4+2*H i j) := by
    funext i j;rw [two,expand h];omega
  funext i j;rw [three,expand h];omega
theorem impossible : False := by
  have e : ∀ i, step R (step R (step R (step R R))) i i=168 := by
    intro i;rw [fourth h,expand h,h.zero,show H i i=2 by simp [H,eqI],show eqI i i=1 from if_pos rfl]
    decide
  have z : total (walk R)=10752 := by
    unfold total walk;simp only [scale]
    change S ids.ls (fun i => step R (step R (step R (step R R))) i i)=10752
    simp only [e,constant,ids,List.length_ofFn];decide
  obtain ⟨t,y⟩ := byFive h;omega
#print axioms impossible
end Grid
namespace Grid
def ind (a b : Nat) : Int := if a=b then 1 else 0
theorem census : ∀ u : Fin 8,
    S (List.ofFn (fun i : I => i)) (fun i => ind u.val (om i))=8 ∧
    S (List.ofFn (fun i : I => i)) (fun i => ind u.val (ht i))=8 := by decide +kernel
theorem stripe (i : I) :
    S ids.ls (fun j => eqI (om i) (om j))=8 ∧ S ids.ls (fun j => eqI (ht i) (ht j))=8 := by
  have e : ∀ x y : Nat, ind x y=eqI x y := by
    intro x y;by_cases h : x=y <;> simp [ind,eqI,h]
  have x := (census ⟨om i,by unfold om;omega⟩).1
  have y := (census ⟨ht i,by unfold ht;omega⟩).2
  simp only [e] at x y;exact ⟨x,y⟩
theorem symI (x y : Nat) : eqI x y=eqI y x := by
  by_cases e : x=y
  · subst x;rfl
  · simp [eqI,e,Ne.symm e]
theorem diagonal (x y : Nat) : 0≤eqI x y := by unfold eqI;split <;> decide
structure Thin (R : Mat) : Prop where
  bit : ∀ i j, R i j=0 ∨ R i j=1
  sym : ∀ i j, R i j=R j i
  zero : ∀ i, R i i=0
  bound : ∀ i j, i≠j → S ids.ls (fun k => R i k*R k j)+R i j+H i j≤1
  rows : ∀ i j, S ids.ls (fun k => R i k*eqI (om k) (om j))=1-eqI (om i) (om j)
  cols : ∀ i j, S ids.ls (fun k => R i k*eqI (ht k) (ht j))=1-eqI (ht i) (ht j)
variable {R : Mat}
theorem Thin.degree (h : Thin R) (i : I) : S ids.ls (R i)=7 := by
  have z := congrArg (S ids.ls) (funext (h.rows i))
  rw [swap,sub,constant,(stripe i).1] at z
  have e : ∀ k, S ids.ls (fun j => R i k*eqI (om k) (om j))=R i k*8 := by
    intro k;rw [scale,(stripe k).1]
  simp only [e,right] at z
  rw [show ids.ls.length=64 by rw [ids,List.length_ofFn]] at z;omega
theorem Thin.full (h : Thin R) : Net R where
  bit := h.bit
  sym := h.sym
  zero := h.zero
  deg := h.degree
  spread i j := by
    unfold H;simp only [Int.mul_add,add,h.rows,h.cols];omega
  path i j := by
    have t := extSum ids (fun u => S ids.ls (fun k => R i k*R k u)+R i u+H i u)
      (fun u => 8*eqI i u+1) (by
        intro u;dsimp only;by_cases e : i=u
        · subst u
          have w : (fun k => R i k*R k i)=R i := by
            funext k;rw [h.sym k i];rcases h.bit i k with a|a <;> simp [a]
          rw [w,h.degree,h.zero];simp [H,eqI]
        · rw [show eqI i u=0 from if_neg e];have := h.bound i u e;omega) (by
        rw [add,add,add,swap,scale,deltaOne,constant]
        have y : ∀ k, S ids.ls (fun u => R i k*R k u)=R i k*7 := by
          intro k;rw [scale,h.degree]
        have z : S ids.ls (H i)=16 := by unfold H;rw [add,(stripe i).1,(stripe i).2];decide
        simp only [y,right,h.degree,z]
        rw [show ids.ls.length=64 by rw [ids,List.length_ofFn]];decide)
    exact congrFun t j
theorem Thin.never (h : Thin R) : False := impossible h.full
#print axioms Thin.never
end Grid
namespace Grid
open Boundary
variable {V W : Type} {p : Boundary V W} {A : Matrix V}
theorem injectSum (u : Universe V) (f : I → V) (a : ∀ i j, f i=f j → i=j)
    (z : V → Int) (b : ∀ v, z v=0 ∨ z v=1) : S ids.ls (fun i => z (f i))≤S u.ls z := by
  have t := swap ids.ls u.ls (fun i v => eqI (f i) v*z v)
  simp only [delta] at t;rw [t]
  apply mono;intro v _;dsimp only
  by_cases e : ∃ i, f i=v
  · obtain ⟨i,rfl⟩ := e
    have w : ∀ j, eqI (f j) (f i)=eqI j i := by
      intro j;by_cases r : j=i
      · subst j;simp [eqI]
      · simp [eqI,r,show f j≠f i from fun g => r (a j i g)]
    have q : ∀ j, eqI (f j) (f i)=eqI i j := by
      intro j;rw [w];by_cases r : j=i
      · subst j;rfl
      · simp [eqI,r,Ne.symm r]
    simp only [q,right,deltaOne,Int.one_mul,Int.le_refl]
  · have r : ∀ i, eqI (f i) v=0 := fun i => if_neg (fun t => e ⟨i,t⟩)
    simp only [r,Int.zero_mul,constant,Int.mul_zero];have := b v;omega
structure Table (p : Boundary V W) where
  line : I → V
  inj : ∀ i j, line i=line j → i=j
  row : I → W
  col : I → W
  x : ∀ i j, p.C (line i) (row j)=eqI (om i) (om j)
  y : ∀ i j, p.C (line i) (col j)=eqI (ht i) (ht j)
namespace Table
variable (g : Table p)
def mat (A : Matrix V) : Mat := fun i j => A (g.line i) (g.line j)
theorem overlap (i j : I) (n : i≠j) : H i j≤S p.points.ls (fun w => p.C (g.line i) w*p.C (g.line j) w) := by
  have b : ∀ w ∈ p.points.ls, 0≤p.C (g.line i) w*p.C (g.line j) w := by
    intro w _;rcases p.binary (g.line i) w with a|a <;> rcases p.binary (g.line j) w with r|r <;> simp [a,r]
  have r := term p.points.ls _ b (g.row j) (p.points.all _)
  have c := term p.points.ls _ b (g.col j) (p.points.all _)
  simp only [g.x,g.y,show ∀ a : Nat, eqI a a=1 from fun a => if_pos rfl,Int.mul_one] at r c
  unfold H
  by_cases a : om i=om j
  · have t : ht i≠ht j := by intro t;apply n;apply Fin.ext;unfold om at a;unfold ht at t;omega
    rw [show eqI (ht i) (ht j)=0 from if_neg t];omega
  · rw [show eqI (om i) (om j)=0 from if_neg a];omega
def Closed (A : Matrix V) (w : W) := ∀ i v, A (g.line i) v=1 → p.C v w=1 → ∃ j, g.line j=v
theorem exactRow (h : p.Full A) (w : W) (z : g.Closed A w) (i : I) :
    S ids.ls (fun k => A (g.line i) (g.line k)*p.C (g.line k) w)=1-p.C (g.line i) w := by
  have b : ∀ v, A (g.line i) v*p.C v w=0 ∨ A (g.line i) v*p.C v w=1 := by
    intro v;rcases h.bitA (g.line i) v with a|a <;> rcases p.binary v w with r|r <;> simp [a,r]
  have t := injectSum p.lines g.line g.inj _ b
  have s := h.spread (g.line i) w
  have d := nn ids.ls (fun k => A (g.line i) (g.line k)*p.C (g.line k) w) (by
    intro k _;dsimp only;have := b (g.line k);omega)
  rcases p.binary (g.line i) w with a|a
  · obtain ⟨v,e⟩ := pick p.lines _ b (by omega)
    have r : A (g.line i) v=1 ∧ p.C v w=1 := by
      rcases h.bitA (g.line i) v with l|l <;> rcases p.binary v w with m|m <;> simp [l,m] at e ⊢
    obtain ⟨j,rfl⟩ := z i v r.1 r.2
    have y := term ids.ls (fun k => A (g.line i) (g.line k)*p.C (g.line k) w)
      (by intro k _;dsimp only;have := b (g.line k);omega) j (ids.all j)
    dsimp only at y;omega
  · omega
theorem obstruct (h : p.Full A) (r : ∀ j, g.Closed A (g.row j)) (c : ∀ j, g.Closed A (g.col j)) : False := by
  apply Thin.never (R:=g.mat A)
  refine ⟨fun i j => h.bitA _ _,fun i j => h.sym _ _,fun i => h.zero _,?_,?_,?_⟩
  · intro i j n
    have a := h.path (g.line i) (g.line j)
    rw [show eqI (g.line i) (g.line j)=0 from if_neg (fun e => n (g.inj i j e))] at a
    have b := injectSum p.lines g.line g.inj (fun v => A (g.line i) v*A (g.line j) v) (by
      intro v;rcases h.bitA (g.line i) v with l|l <;> rcases h.bitA (g.line j) v with m|m <;> simp [l,m])
    have := g.overlap i j n;dsimp only at b;have := h.sym (g.line i) (g.line j)
    unfold mat;simp only [show ∀ k, A (g.line k) (g.line j)=A (g.line j) (g.line k) from fun k => h.sym _ _]
    omega
  · intro i j;simpa only [mat,g.x] using g.exactRow h _ (r j) i
  · intro i j;simpa only [mat,g.y] using g.exactRow h _ (c j) i
#print axioms obstruct
end Table
end Grid
namespace Grid
def mul := prod ids
def deg (R : Mat) (i : I) := S ids.ls (R i)
def act (R : Mat) (x : I → Int) (i : I) := S ids.ls (fun k => R i k*x k)
def Sym (R : Mat) := ∀ i j, R i j=R j i
def L (i j : I) := 8*eqI i j+1-H i j
def gap (R : Mat) (i j : I) := L i j-R i j-mul R R i j
def debt (R : Mat) (i : I) := 7-deg R i
def mass (R : Mat) := S ids.ls (debt R)
theorem HS : Sym H := by
  intro i j;unfold H;rw [symI (om i),symI (ht i)]
theorem LS : Sym L := by
  intro i j;unfold L;rw [HS i j]
  by_cases n : i=j
  · subst j;rfl
  · simp [eqI,n,Ne.symm n]
theorem trans {R Q : Mat} (r : Sym R) (q : Sym Q) (i j : I) :
    mul R Q i j=mul Q R j i := by
  unfold mul prod;congr 1;funext k;rw [r i k,q k j,Int.mul_comm]
theorem gs {R : Mat} (s : Sym R) : Sym (gap R) := by
  intro i j;unfold gap;rw [LS i j,s i j,trans s s i j]
theorem hdeg (i : I) : S ids.ls (H i)=16 := by
  unfold H;rw [add,(stripe i).1,(stripe i).2];decide
theorem countIds : ids.ls.length=64 := by rw [ids,List.length_ofFn]
theorem ldeg (i : I) : S ids.ls (L i)=56 := by
  unfold L;rw [sub,add,scale,deltaOne,constant,hdeg,countIds];decide
theorem mixedStripes (i j : I) :
    S ids.ls (fun k => eqI (om i) (om k)*eqI (ht j) (ht k))=1 := by
  let w : I := ⟨8*om i+ht j,by unfold om ht;omega⟩
  have a : om w=om i := by simp only [w,om,ht];omega
  have b : ht w=ht j := by simp only [w,om,ht];omega
  have e : (fun k => eqI (om i) (om k)*eqI (ht j) (ht k))=eqI w := by
    funext k;by_cases u : w=k
    · subst k;simp [eqI,a,b]
    rw [show eqI w k=0 from if_neg u]
    by_cases t : om i=om k
    · have n : ht j≠ht k := by
        intro g;apply u;apply Fin.ext;unfold om at a t;unfold ht at b g;omega
      simp [eqI,n]
    · simp [eqI,t]
  rw [e,deltaOne]
theorem sameStripes (v : I → Nat) (s : ∀ i, S ids.ls (fun k => eqI (v i) (v k))=8)
    (i j : I) : S ids.ls (fun k => eqI (v i) (v k)*eqI (v j) (v k))=8*eqI (v i) (v j) := by
  have e : ∀ k, eqI (v i) (v k)*eqI (v j) (v k)=eqI (v i) (v k)*eqI (v i) (v j) := by
    intro k;by_cases h : v i=v k
    · rw [← h,symI (v j)]
    · simp [eqI,h]
  simp only [e,right,s]
theorem hSquare (i j : I) : mul H H i j=8*H i j+2 := by
  unfold mul prod;simp only [show ∀ k, H k j=H j k from fun k => HS k j]
  have t : S ids.ls (fun k => eqI (ht i) (ht k)*eqI (om j) (om k))=1 := by
    simp only [Int.mul_comm (eqI (ht i) _)];exact mixedStripes j i
  unfold H;simp only [Int.add_mul,Int.mul_add,add,mixedStripes,t,
    sameStripes om (fun k => (stripe k).1),sameStripes ht (fun k => (stripe k).2)]
  rw [symI (om j) (om i),symI (ht j) (ht i)];omega
theorem LH (i j : I) : mul L H i j=14 := by
  unfold mul prod L
  simp only [Int.sub_mul,Int.add_mul,Int.one_mul,Int.mul_assoc,sub,add,scale,delta]
  have a : S ids.ls (fun k => H k j)=16 := by
    simp only [show ∀ k, H k j=H j k from fun k => HS k j];exact hdeg j
  have b := hSquare i j;unfold mul prod at b;omega
theorem commute (R : Mat) (s : Sym R) (i j : I) :
    mul R (gap R) i j-mul (gap R) R i j =
    deg R i-deg R j-mul R H i j+mul R H j i := by
  have w : ∀ x y, mul R (gap R) x y=
      8*R x y+deg R x-mul R H x y-mul R R x y-mul R (mul R R) x y := by
    intro x y
    have e : S ids.ls (fun k => R x k*eqI k y)=R x y := by
      have t : ∀ k, R x k*eqI k y=eqI y k*R x k := by
        intro k;by_cases z : k=y
        · subst k;simp [eqI]
        · simp [eqI,z,Ne.symm z]
      simp only [t,delta]
    unfold mul prod gap L deg
    simp only [Int.mul_sub,Int.mul_add,Int.mul_one,sub,add,Int.mul_left_comm (R x _) 8,scale,e]
    rfl
  have t : mul R (mul R R) j i=mul R (mul R R) i j :=
    (trans s (show Sym (mul R R) from fun x y => trans s s x y) j i).trans (assoc ids R R R i j)
  rw [trans (gs s) s i j,w,w,t,s j i,trans s s j i];omega
theorem project (R : Mat) (i j : I) :
    mul (gap R) H i j=14-mul R H i j-mul R (mul R H) i j := by
  rw [show mul R (mul R H) i j=mul (mul R R) H i j from (assoc ids R R H i j).symm,← LH i j]
  unfold mul prod gap;simp only [Int.sub_mul,sub];rfl
theorem load (R : Mat) (i : I) :
    S ids.ls (gap R i)=8*debt R i+act R (debt R) i := by
  have t : S ids.ls (mul R R i)=7*deg R i-act R (debt R) i := by
    unfold mul prod act debt deg;rw [swap]
    simp only [scale,Int.mul_sub,sub,right];rw [Int.mul_comm 7];omega
  unfold gap;rw [sub,sub,ldeg,t];unfold debt deg at *;omega
theorem coverCost (R : Mat) (i : I) :
    act R (fun k => debt R k+act R (debt R) k) i+
      act H (debt R) i+act (gap R) (debt R) i=8*debt R i+mass R := by
  have a : act R (fun k => act R (debt R) k) i=act (mul R R) (debt R) i := by
    unfold act mul prod;simp only [← scale,← right,Int.mul_assoc];rw [swap]
  have b : act (gap R) (debt R) i=8*debt R i+mass R-act H (debt R) i-
      act R (debt R) i-act (mul R R) (debt R) i := by
    unfold act gap L mass
    simp only [Int.sub_mul,Int.add_mul,Int.one_mul,Int.mul_assoc,sub,add,scale,delta]
  rw [b,show act R (fun k => debt R k+act R (debt R) k) i=
    act R (debt R) i+act R (fun k => act R (debt R) k) i by
      unfold act;simp only [Int.mul_add,add],a];omega
structure Partial (R : Mat) : Prop where
  bit : ∀ i j, R i j=0 ∨ R i j=1
  sym : Sym R
  zero : ∀ i, R i i=0
  bound : ∀ i j, i≠j → mul R R i j+R i j+H i j≤1
  cap : ∀ i j, mul R H i j≤2-H i j
def Good (R : Mat) (i : I) := debt R i=0
def Private (R : Mat) (i a : I) := R i a=1 ∧ Good R a ∧
    ∀ k, R a k=1 → k≠i → Good R k
def charge (R : Mat) (i : I) := debt R i+act R (debt R) i
def far (R : Mat) (i : I) := S ids.ls (fun k => if i=k then 0 else
    H i k*debt R k+gap R i k*debt R k)
theorem Hpos (i j : I) : 0≤H i j := Int.add_nonneg (diagonal _ _) (diagonal _ _)
theorem Hdiag (i : I) : H i i=2 := by simp [H,eqI]
namespace Partial
variable {R : Mat} (p : Partial R)
include p
theorem diag (i : I) : gap R i i=debt R i := by
  have e : mul R R i i=deg R i := by
    unfold mul prod deg;congr 1;funext k
    rw [p.sym k i];rcases p.bit i k with h|h <;> simp [h]
  unfold gap L debt;rw [e,Hdiag,p.zero,show eqI i i=1 from if_pos rfl];omega
theorem capacity (i : I) : 0≤debt R i ∧
    (Good R i → ∀ j, mul R H i j=2-H i j) := by
  have z : S ids.ls (mul R H i)=deg R i*16 := by
    unfold mul prod deg;rw [swap];simp only [scale,hdeg,right]
  have w : S ids.ls (fun j => 2-H i j)=112 := by
    rw [sub,constant,hdeg,countIds];decide
  have b := mono ids.ls (mul R H i) (fun j => 2-H i j) (fun j _ => p.cap i j)
  unfold Good debt;refine ⟨by omega,?_⟩
  intro e;exact congrFun (extSum ids _ _ (p.cap i) (by omega))
theorem positive (i j : I) : 0≤gap R i j := by
  by_cases e : i=j
  · subst j;rw [p.diag];exact (p.capacity i).1
  · unfold gap L;rw [show eqI i j=0 from if_neg e];have := p.bound i j e;omega
theorem mulPos (i j : I) : 0≤mul R R i j := by
  apply nn;intro k _;rcases p.bit i k with a|a <;> rcases p.bit k j with b|b <;> simp [a,b]
theorem limit (i j : I) (n : i≠j) : gap R i j+R i j≤1 := by
  unfold gap L;rw [show eqI i j=0 from if_neg n]
  have := p.mulPos i j;have := Hpos i j;omega
theorem nonneg (i : I) : 0≤act R (debt R) i := by
  apply nn;intro j _;rcases p.bit i j with a|a <;> simp [a,(p.capacity j).1]
theorem terms (i k : I) (r : R i k=1) : debt R k≤act R (debt R) i := by
  have z := term ids.ls (fun j => R i j*debt R j) (by
    intro j _;rcases p.bit i j with a|a <;> simp [a,(p.capacity j).1]) k (ids.all k)
  simpa only [r,Int.one_mul] using z
theorem noDebt (i : I) (h : Good R i) (v : ∀ k, R i k=1 → Good R k) (j : I) :
    gap R i j=0 := by
  have a : act R (debt R) i=0 := by
    have t : (fun k => R i k*debt R k)=fun _ => 0 := by
      funext k;rcases p.bit i k with e|e
      · simp [e]
      · simp [show debt R k=0 from v k e]
    unfold act;rw [t,constant,Int.mul_zero]
  have z := term ids.ls (gap R i) (fun k _ => p.positive i k) j (ids.all j)
  rw [load,a,show debt R i=0 from h] at z;have := p.positive i j;omega
theorem farPos (i : I) : 0≤far R i := by
  apply nn;intro j _;dsimp only;split
  · omega
  · exact Int.add_nonneg (Int.mul_nonneg (Hpos i j) (p.capacity j).1)
      (Int.mul_nonneg (p.positive i j) (p.capacity j).1)
theorem ledger (i : I) :
    act R (charge R) i+far R i=deg R i*debt R i+mass R-debt R i := by
  have e : (fun k => if i=k then (0:Int) else H i k*debt R k+gap R i k*debt R k)=
      (fun k => (H i k*debt R k+gap R i k*debt R k)-
        eqI i k*(2*debt R i+debt R i*debt R i)) := by
    funext k;by_cases t : i=k
    · subst k;simp [eqI,p.diag,Hdiag]
    · simp [eqI,t]
  have z := coverCost R i
  have l : deg R i*debt R i=7*debt R i-debt R i*debt R i := by
    rw [← Int.sub_mul,show 7-debt R i=deg R i by unfold debt;omega]
  unfold far;rw [e,sub,add,right,deltaOne]
  unfold charge;unfold act at *;omega
theorem tested (i a : I) (e : R i a=1) (b : charge R a≤debt R i) :
    Private R i a := by
  have r : R a i=1 := (p.sym a i).trans e
  have t := p.terms a i r;have := (p.capacity a).1
  unfold charge at b
  refine ⟨e,by unfold Good;omega,?_⟩
  intro k y n
  let f := fun j => R a j*debt R j-eqI i j*debt R i
  have u : ∀ j ∈ ids.ls, 0≤f j := by
    intro j _;unfold f;by_cases x : i=j
    · subst j;simp [eqI,r]
    · rcases p.bit a j with v|v <;> simp [eqI,x,v,(p.capacity j).1]
  have z := term ids.ls f u k (ids.all k)
  unfold f at z;rw [sub,right,deltaOne,show eqI i k=0 from if_neg (Ne.symm n),y] at z
  have := (p.capacity k).1;unfold Good;unfold act at *;omega
theorem obstruction (i : I) (no : ¬∃ a, Private R i a) : 7+far R i≤mass R := by
  have z := mono ids.ls (fun a => R i a*(debt R i+1)) (fun a => R i a*charge R a) (by
    intro a _;rcases p.bit i a with e|e
    · simp [e]
    · have v : ¬charge R a≤debt R i := fun b => no ⟨a,p.tested i a e b⟩
      simp [e];omega)
  rw [right,Int.mul_add,Int.mul_one] at z
  change deg R i*debt R i+deg R i≤act R (charge R) i at z
  have := p.ledger i;have : debt R i=7-deg R i := rfl;omega
theorem across (i j : I) (a : Good R i) (b : Good R j) :
    mul R (gap R) i j=mul (gap R) R i j := by
  have z := commute R p.sym i j
  rw [(p.capacity i).2 a,(p.capacity j).2 b,HS j i] at z
  unfold Good debt at a b;omega
theorem silent (i : I) (u : Good R i) (v : ∃ a, Private R i a)
    (j : I) (w : Good R j) : gap R i j=0 := by
  obtain ⟨a,e,h,c⟩ := v
  have b := p.noDebt a h (by
    intro k r;by_cases t : k=i
    · subst k;exact u
    · exact c k r t)
  have x := p.across a j h w
  have y : mul (gap R) R a j=0 := by unfold mul prod;simp only [b,Int.zero_mul,constant,Int.mul_zero]
  have z := term ids.ls (fun k => R a k*gap R k j) (by
    intro k _;rcases p.bit a k with t|t <;> simp [t,p.positive k j]) i (ids.all i)
  dsimp only at z;rw [p.sym a i,e] at z
  rw [y] at x;unfold mul prod at x;have := p.positive i j;omega
end Partial
structure Witness (R : Mat) extends Partial R where
  get : I → I
  valid : ∀ i, ¬Good R i → Private R i (get i)
  quiet : ∀ i j, Good R i → Good R j → gap R i j=0
namespace Witness
variable {R : Mat} (p : Witness R)
def patch (i j : I) := if Good R i then 0 else gap R (p.get i) j
def B (i j : I) := R i j+p.patch i j
theorem lower (i j : I) : Good R j → p.patch i j=0 := by
  intro g;unfold patch;split
  · rfl
  · next n => exact p.quiet _ _ (p.valid i n).2.1 g
theorem off (i : I) (ni : ¬Good R i) : p.get i≠i := by
  intro e;have t := (p.valid i ni).1;rw [e,p.zero] at t;contradiction
theorem probe (i j : I) (ni : ¬Good R i) (v : Good R j) :
    mul R (gap R) (p.get i) j=gap R i j := by
  obtain ⟨r,_,h⟩ := p.valid i ni
  have e : (fun k => R (p.get i) k*gap R k j)=(fun k => eqI i k*gap R i j) := by
    funext k;by_cases n : k=i
    · subst k;rw [p.sym (p.get i) i,r];simp [eqI]
    · rcases p.bit (p.get i) k with a|a
      · simp [a,eqI,Ne.symm n]
      · have b := p.quiet k j (h k a n) v
        simp [b,eqI,Ne.symm n]
  unfold mul prod;rw [e,right,deltaOne,Int.one_mul]
theorem ws : Sym p.patch := by
  intro i j
  by_cases ni : Good R i
  · rw [p.lower j i ni,patch,if_pos ni]
  by_cases nj : Good R j
  · rw [p.lower i j nj,patch,if_pos nj]
  rw [patch,patch,if_neg ni,if_neg nj]
  have a := p.probe i (p.get j) ni (p.valid j nj).2.1
  rw [p.toPartial.across _ _ (p.valid i ni).2.1 (p.valid j nj).2.1,
      trans (gs p.sym) p.sym,p.probe j _ nj (p.valid i ni).2.1,gs p.sym j (p.get i),
      gs p.sym i (p.get j)] at a
  exact a
theorem bs : Sym p.B := fun i j => by unfold B;rw [p.sym i j,p.ws i j]
theorem same (i : I) (h : Good R i) (j : I) : p.B i j=R i j := by
  unfold B;rw [p.ws,p.lower _ _ h,Int.add_zero]
theorem bitB (i j : I) : p.B i j=0 ∨ p.B i j=1 := by
  by_cases ni : Good R i
  · rw [p.same i ni];exact p.bit _ _
  by_cases e : R i j=1
  · have r := p.valid i ni
    by_cases a : p.get i=j
    · subst j;rw [B,p.lower _ _ r.2.1,Int.add_zero];exact p.bit _ _
    have t := term ids.ls (fun k => R (p.get i) k*R k j) (by
      intro k _;rcases p.bit (p.get i) k with x|x <;> rcases p.bit k j with y|y <;> simp [x,y]) i (ids.all i)
    dsimp only at t;rw [p.sym (p.get i) i,r.1,e] at t
    have b := p.toPartial.positive (p.get i) j;have := Hpos (p.get i) j
    have := p.bit (p.get i) j
    rw [B,patch,if_neg ni];unfold gap L mul prod;unfold gap L mul prod at b
    rw [show eqI (p.get i) j=0 from if_neg a] at b ⊢;omega
  · by_cases n : p.get i=j
    · subst j;rw [B,p.lower _ _ (p.valid i ni).2.1,Int.add_zero];exact p.bit _ _
    have := p.toPartial.limit _ _ n;have := p.toPartial.positive (p.get i) j
    have := p.bit (p.get i) j;have := p.bit i j;rw [B,patch,if_neg ni];omega
theorem zeroB (i : I) : p.B i i=0 := by
  by_cases ni : Good R i
  · rw [p.same i ni,p.zero]
  have a := p.toPartial.limit _ _ (p.off i ni)
  rw [p.sym (p.get i) i,(p.valid i ni).1] at a
  have := p.toPartial.positive (p.get i) i;rw [B,patch,if_neg ni,p.zero];omega
theorem uniqueTerm (i : I) (ni : ¬Good R i) (x : I → Int) (h : ∀ k, Good R k → x k=0) :
    act R x (p.get i)=x i := by
  have a : (fun k => R (p.get i) k*x k)=(fun k => eqI i k*x k) := by
    funext k;by_cases t : k=i
    · subst k;rw [p.sym (p.get i) i,(p.valid i ni).1];simp [eqI]
    · rcases p.bit (p.get i) k with u|u
      · simp [u,eqI,Ne.symm t]
      · rw [h k ((p.valid i ni).2.2 _ u t)];simp
  unfold act;rw [a,delta]
theorem weight (i : I) : S ids.ls (p.patch i)=debt R i := by
  by_cases ni : Good R i
  · unfold patch;simp [ni,constant,show debt R i=0 from ni]
  unfold patch;simp only [if_neg ni];rw [load,show debt R (p.get i)=0 from (p.valid i ni).2.1,
    p.uniqueTerm i ni (debt R) (fun _ a => a)];omega
theorem regular (i : I) : deg p.B i=7 := by
  unfold deg B;rw [add,p.weight];unfold debt deg;omega
theorem projection (i j : I) : mul p.patch H i j=2-H i j-mul R H i j := by
  by_cases ni : Good R i
  · rw [(p.toPartial.capacity i).2 ni];simp [mul,prod,patch,ni,constant]
  let x := fun k => 2-H k j-mul R H k j
  have a := p.uniqueTerm i ni x (by intro k e;unfold x;rw [(p.toPartial.capacity k).2 e];omega)
  unfold x act at a
  simp only [Int.mul_sub,sub,right] at a
  have u : S ids.ls (R (p.get i))=7 := by
    have v := (p.valid i ni).2.1;unfold Good debt deg at v;omega
  have z := (p.toPartial.capacity _).2 (p.valid i ni).2.1 j
  rw [show mul p.patch H i j=mul (gap R) H (p.get i) j by simp [mul,prod,patch,ni]]
  rw [project];unfold mul prod at *;omega
theorem spread (i j : I) : mul p.B H i j=2-H i j := by
  have a := p.projection i j
  unfold B mul prod;simp only [Int.add_mul,add];unfold mul prod at a;omega
theorem cell (i j : I) (a : Good R i) : gap p.B i j=0 := by
  have e : mul R p.patch i j=gap R i j := by
    by_cases nj : Good R j
    · rw [p.quiet i j a nj];unfold mul prod;simp only [fun k => p.lower k j nj,Int.mul_zero,constant,Int.mul_zero]
    have r := p.probe j i nj a
    rw [p.toPartial.across _ _ (p.valid j nj).2.1 a,trans (gs p.sym) p.sym,gs p.sym j i] at r
    unfold mul prod at r ⊢
    rw [← r];congr 1;funext k;rw [p.ws k j,patch,if_neg nj,gs p.sym k (p.get j)]
  have b : mul p.B p.B i j=mul R R i j+mul R p.patch i j := by
    unfold mul prod;simp only [p.same i a]
    unfold B;simp only [Int.mul_add,add]
  change L i j-p.B i j-mul p.B p.B i j=0
  rw [p.same i a,b,e];unfold gap;omega
theorem finished (i j : I) : gap p.B i j=0 := by
  by_cases ni : Good R i
  · exact p.cell i j ni
  have z := commute p.B p.bs (p.get i) j
  rw [p.regular,p.regular,p.spread,p.spread,HS j (p.get i)] at z
  have a : mul (gap p.B) p.B (p.get i) j=0 := by
    unfold mul prod;simp only [p.cell _ _ (p.valid i ni).2.1,Int.zero_mul,constant,Int.mul_zero]
  have b : mul p.B (gap p.B) (p.get i) j=gap p.B i j := by
    unfold mul prod;simp only [p.same _ (p.valid i ni).2.1]
    exact p.uniqueTerm i ni (fun k => gap p.B k j) (fun k w => p.cell k j w)
  omega
theorem complete : Net p.B where
  bit := p.bitB
  sym := p.bs
  zero := p.zeroB
  deg := p.regular
  path i j := by
    have z := p.finished i j;unfold gap L mul prod at z;omega
  spread := p.spread
#print axioms complete
end Witness
namespace Partial
variable {R : Mat} (p : Partial R)
include p
theorem blocked (q : ∀ i j, Good R i → Good R j → gap R i j=0) : ∃ i, ¬Good R i ∧ ¬∃ a, Private R i a := by
  apply Classical.byContradiction;intro n
  have z : ∀ i, ¬Good R i → ∃ a, Private R i a := by
    intro i u;apply Classical.byContradiction;intro r;exact n ⟨i,u,r⟩
  let w : Witness R := ⟨p,fun i => if v : Good R i then i else Classical.choose (z i v),by
    intro i b;dsimp only;rw [dif_neg b];exact Classical.choose_spec (z i b),q⟩
  exact impossible w.complete
theorem localBound : ∃ i, (¬∃ a, Private R i a) ∧ 7+far R i≤mass R := by
  by_cases g : ∀ i, ∃ a, Private R i a
  · obtain ⟨i,_,z⟩ := p.blocked (fun i j a b => p.silent i a (g i) j b)
    exact False.elim (z (g i))
  apply Classical.byContradiction;intro n
  apply g;intro i;apply Classical.byContradiction;intro z
  exact n ⟨i,z,p.obstruction i z⟩
#print axioms localBound
end Partial
def X (v : I → Nat) (i j : I) := eqI (v i) (v j)
def miss (R : Mat) (v : I → Nat) (i j : I) := 1-X v i j-mul R (X v) i j
structure Axis (R : Mat) (v : I → Nat) : Prop where
  sum : ∀ i, S ids.ls (X v i)=8
  proj : ∀ i j, mul H (X v) i j=8*X v i j+1
  pos : ∀ i j, 0≤miss R v i j
structure Board (R : Mat) : Prop extends Partial R where
  row : Axis R om
  col : Axis R ht
theorem XS (v : I → Nat) : Sym (X v) := fun _ _ => symI _ _
theorem XP (v : I → Nat) (i j : I) : 0≤X v i j := diagonal _ _
theorem XD (v : I → Nat) (i : I) : X v i i=1 := if_pos rfl
theorem rp (i j : I) : mul H (X om) i j=8*X om i j+1 := by
  unfold mul prod;rw [show (fun k => H i k*X om k j)=(fun k => H i k*X om j k)
    by funext k;rw [XS om k j]]
  unfold H X;rw [show (fun k => (eqI (om i) (om k)+eqI (ht i) (ht k))*eqI (om j) (om k))=
    (fun k => eqI (om i) (om k)*eqI (om j) (om k)+eqI (om j) (om k)*eqI (ht i) (ht k)) by
      funext k;rw [Int.add_mul,Int.mul_comm (eqI (ht i) _)]]
  rw [add,sameStripes om (fun k => (stripe k).1),mixedStripes]
theorem cp (i j : I) : mul H (X ht) i j=8*X ht i j+1 := by
  unfold mul prod;rw [show (fun k => H i k*X ht k j)=(fun k => H i k*X ht j k)
    by funext k;rw [XS ht k j]]
  unfold H X;simp only [Int.add_mul,add,mixedStripes,sameStripes ht (fun k => (stripe k).2)]
  omega
theorem join (R : Mat) (i j : I) : miss R om i j+miss R ht i j=2-H i j-mul R H i j := by
  have t : mul R H i j=mul R (X om) i j+mul R (X ht) i j := by
    unfold mul prod H X;simp only [Int.mul_add,add]
  unfold miss;rw [t];change 1-X om i j-_+(1-X ht i j-_)=2-(X om i j+X ht i j)-_;omega
theorem productSum (A B : Mat) (b : Sym B) (j : I) :
    S ids.ls (fun i => mul B A i j)=S ids.ls (fun k => deg B k*A k j) := by
  unfold mul prod deg;rw [swap];congr 1;funext k
  simp only [right,show ∀ i, B i k=B k i from fun i => b i k]
theorem sx {R : Mat} {v : I → Nat} (a : Axis R v) (i : I) :
    S ids.ls (fun k => X v k i)=8 := by simp only [show ∀ k, X v k i=X v i k from fun k => XS _ k i];exact a.sum i
namespace Partial
variable {R : Mat} (p : Partial R) {v : I → Nat}
include p
theorem missSum (a : Axis R v) (j : I) : S ids.ls (fun i => miss R v i j)=act (X v) (debt R) j := by
  have e : (fun i => X v j i*debt R i)=(fun i => 7*X v i j-deg R i*X v i j) := by
    funext i;rw [XS v j i,debt,Int.mul_sub,Int.mul_comm _ 7,Int.mul_comm _ (deg R i)]
  unfold miss act;rw [sub,sub,constant,countIds,sx a,productSum _ _ p.sym,e,sub,scale,sx a];omega
omit p in
theorem projectX (a : Axis R v) (i j : I) :
    mul (gap R) (X v) i j=debt R i+mul R (miss R v) i j := by
  have e : mul L (X v) i j=7 := by
    have z := a.proj i j;unfold mul prod at *
    unfold L;simp only [Int.sub_mul,Int.add_mul,Int.one_mul,Int.mul_assoc,sub,add,scale,delta,sx a];omega
  have y : mul (mul R R) (X v) i j=mul R (mul R (X v)) i j := assoc ids _ _ _ _ _
  have w : mul (gap R) (X v) i j=mul L (X v) i j-mul R (X v) i j-mul (mul R R) (X v) i j := by
    unfold mul prod gap;simp only [Int.sub_mul,sub];rfl
  rw [w,e,y];unfold miss mul prod debt deg;simp only [Int.mul_sub,Int.mul_one,sub];omega
theorem column (a : Axis R v) (i j : I) :
    gap R i j≤debt R i+mul R (miss R v) i j := by
  rw [← projectX a]
  have z := term ids.ls (fun k => gap R i k*X v k j)
    (fun k _ => Int.mul_nonneg (p.positive _ _) (XP _ _ _)) j (ids.all j)
  simpa only [XD,Int.mul_one] using z
omit p in
theorem missZero (a : Axis R v) (i j : I) (g : Good R i) : miss R v i j=0 := by
  have z : S ids.ls (miss R v i)=0 := by
    unfold miss;rw [sub,sub,constant,countIds,a.sum]
    have e : S ids.ls (mul R (X v) i)=deg R i*8 := by
      unfold mul prod deg;rw [swap];simp only [scale,a.sum,right]
    rw [e];unfold Good debt at g;omega
  have w := term ids.ls (miss R v i) (fun k _ => a.pos _ _) j (ids.all j)
  have := a.pos i j;omega
theorem pay (a : Axis R v) (i : I) :
    S ids.ls (fun k => mul R (miss R v) k i)≤6*act (X v) (debt R) i := by
  rw [productSum _ _ p.sym,← p.missSum a,← scale]
  apply mono;intro k _;dsimp only
  by_cases g : Good R k
  · rw [missZero a _ _ g];omega
  · have := (p.capacity k).1;unfold Good debt at g this
    exact Int.mul_le_mul_of_nonneg_right (by omega) (a.pos _ _)
theorem activation (i : I) :
    far R i=(act H (debt R) i-2*debt R i)+(act (gap R) (debt R) i-debt R i*debt R i) := by
  have l := p.ledger i;have c := coverCost R i
  rw [show deg R i=7-debt R i by unfold debt;omega,Int.sub_mul] at l
  unfold charge at l;omega
theorem stripeFloor (v : I → Nat) (i : I) : debt R i≤act (X v) (debt R) i := by
  have z := term ids.ls (fun k => X v i k*debt R k)
    (fun k _ => Int.mul_nonneg (XP _ _ _) (p.capacity _).1) i (ids.all i)
  simpa only [XD,Int.one_mul] using z
theorem diagonalCost (i : I) : debt R i*debt R i≤act (gap R) (debt R) i := by
  have z := term ids.ls (fun k => gap R i k*debt R k)
    (fun k _ => Int.mul_nonneg (p.positive _ _) (p.capacity _).1) i (ids.all i)
  simpa only [p.diag] using z
omit p in
theorem hsplit (i : I) : act H (debt R) i=act (X om) (debt R) i+act (X ht) (debt R) i := by
  unfold act H X;simp only [Int.add_mul,add]
end Partial
def SpreadOut (R : Mat) (i : I) :=
  ∃ v, Axis R v ∧ act (X v) (debt R) i=debt R i
namespace Board
variable {R : Mat} (p : Board R)
include p
theorem isolated (i : I) (f : far R i≤1) : SpreadOut R i := by
  have a := p.toPartial.activation i
  rw [Partial.hsplit] at a
  have := p.toPartial.diagonalCost i
  have := p.toPartial.stripeFloor om i;have := p.toPartial.stripeFloor ht i
  by_cases h : act (X om) (debt R) i=debt R i
  · exact ⟨om,p.row,h⟩
  · exact ⟨ht,p.col,by omega⟩
theorem zeroPair (m : mass R≤8) (i j : I) (x : Good R i) (y : Good R j) : gap R i j=0 := by
  by_cases g : ∃ a, Private R i a
  · exact p.toPartial.silent i x g j y
  have w := p.toPartial.obstruction i g
  obtain ⟨v,a,t⟩ := p.isolated i (by omega)
  have h := p.toPartial.pay a i
  have z := term ids.ls (fun k => mul R (miss R v) k i)
    (by intro k _;apply nn;intro u _;rcases p.bit k u with b|b <;> simp [b,a.pos]) j (ids.all j)
  have b := p.toPartial.column a j i
  rw [gs p.sym j i] at b;have := p.toPartial.positive i j
  unfold Good at x y;dsimp only at z;omega
theorem hard (m : mass R≤8) : ∃ i, ¬Good R i ∧ far R i≤1 := by
  obtain ⟨i,u,w⟩ := p.toPartial.blocked (p.zeroPair m)
  have := p.toPartial.obstruction i w;exact ⟨i,u,by omega⟩
#print axioms hard
def outlay (R : Mat) (i k : I) : Int := if i=k then 0 else gap R i k*debt R k
def tax (R : Mat) (i : I) := S ids.ls (outlay R i)
theorem taxEq (i : I) : tax R i=act (gap R) (debt R) i-debt R i*debt R i := by
  have e : outlay R i=(fun k => gap R i k*debt R k-eqI i k*(debt R i*debt R i)) := by
    funext k;by_cases t : i=k
    · subst k;simp [outlay,p.toPartial.diag,eqI]
    · simp [outlay,t,eqI]
  unfold tax act;rw [e,sub,right,deltaOne,Int.one_mul]
theorem major {v : I → Nat} (a : Axis R v) (i k : I) :
    gap R i k ≤ eqI i k*debt R i+outlay R i k+mul R (miss R v) k i := by
  have m : 0≤mul R (miss R v) k i := by
    apply nn;intro j _;rcases p.bit k j with w|w <;> simp [w,a.pos]
  by_cases t : i=k
  · subst k;simp [eqI,outlay,p.toPartial.diag,m];omega
  simp only [outlay,if_neg t,show eqI i k=0 from if_neg t,Int.zero_mul,Int.zero_add]
  by_cases h : Good R k
  · have b := p.toPartial.column a k i
    rw [gs p.sym k i,show debt R k=0 from h] at b
    rw [show debt R k=0 from h];omega
  · have := (p.toPartial.capacity k).1;unfold Good at h
    have z := Int.mul_le_mul_of_nonneg_left (show 1≤debt R k by omega) (p.toPartial.positive i k)
    omega
theorem sharp (i : I) (u : ¬Good R i) (f : far R i≤1) :
    debt R i=1 ∧ tax R i=1 ∧ act H (debt R) i=2 ∧ act R (debt R) i=0 ∧
    ∃ z, debt R z=1 ∧ (∀ k, gap R i k=eqI i k+outlay R i k+R z k) := by
  obtain ⟨v,a,t⟩ := p.isolated i f
  have g := mono ids.ls _ _ (fun k _ => p.major a i k)
  have h := p.toPartial.pay a i;rw [t] at h
  have y := p.toPartial.activation i;rw [← p.taxEq] at y
  have z : 2*debt R i≤act H (debt R) i := by
    rw [Partial.hsplit]
    have := p.toPartial.stripeFloor om i;have := p.toPartial.stripeFloor ht i;omega
  have := (p.toPartial.capacity i).1;unfold Good at u
  have := p.toPartial.nonneg i
  have b : S ids.ls (gap R i)=S ids.ls
      (fun k => eqI i k*debt R i+outlay R i k+mul R (miss R v) k i) := by
    rw [add,add,right,deltaOne,load]
    rw [add,add,right,deltaOne,load] at g;unfold tax at y;omega
  have w := extSum ids _ _ (p.major a i) b
  rw [add,add,right,deltaOne,load] at b
  change _=1*debt R i+tax R i+_ at b
  have one : debt R i=1 := by omega
  have six : S ids.ls (fun k => mul R (miss R v) k i)=6 := by omega
  refine ⟨one,by omega,by omega,by omega,?_⟩
  have sum := p.toPartial.missSum a i;rw [t,one] at sum
  have bits : ∀ j, miss R v j i=0 ∨ miss R v j i=1 := by
    intro j
    have r := term ids.ls (fun k => miss R v k i) (fun k _ => a.pos k i) j (ids.all j)
    have := a.pos j i;dsimp only at r;omega
  obtain ⟨j,e⟩ := pick ids _ bits (by omega)
  have l : (fun k => miss R v k i)=eqI j := by
    symm;apply extSum ids _ _ _ (by rw [deltaOne,sum])
    intro k;by_cases t : j=k
    · subst k;simp [eqI,e]
    · simp [eqI,t,a.pos]
  have r : ∀ k, mul R (miss R v) k i=R j k := by
    intro k
    have b : ∀ m, R k m*miss R v m i=eqI j m*R k m := by
      intro m;rw [show miss R v m i=eqI j m from congrFun l m,Int.mul_comm]
    unfold mul prod;simp only [b,delta];exact p.sym _ _
  simp only [r] at six;change S ids.ls (R j)=6 at six
  refine ⟨j,by unfold debt deg;omega,?_⟩
  intro k;have c := congrFun w k;simpa only [one,Int.mul_one,r] using c
#print axioms sharp
theorem lonely (i : I) (d : debt R i=1) (e : act H (debt R) i=2)
    (j : I) (n : i≠j) (u : ¬Good R j) : H i j=0 := by
  have b := fun k => Int.mul_nonneg (Hpos i k) (p.toPartial.capacity k).1
  have t := extSum ids (fun k => eqI i k*2) (fun k => H i k*debt R k) (by
    intro k;by_cases w : i=k
    · subst k;simp [eqI,Hdiag,d]
    · simp [eqI,w,b k]) (by rw [right,deltaOne];exact (show (1:Int)*2=2 by decide).trans e.symm)
  have l := congrFun t j;simp [eqI,n] at l
  unfold Good at u;have := (p.toPartial.capacity j).1
  have z := Int.mul_le_mul_of_nonneg_left (show 1≤debt R j by omega) (Hpos i j)
  have := Hpos i j;omega
theorem rowGap (i : I) (d : debt R i=1) (v : act R (debt R) i=0) (j : I) :
    mul (gap R) H i j=2 := by
  have w : ∀ k, R i k*mul R H k j=R i k*(2-H k j) := by
    intro k;rcases p.bit i k with e|e
    · simp [e]
    · have q := p.toPartial.terms i k e
      have := (p.toPartial.capacity k).1
      rw [(p.toPartial.capacity k).2 (by unfold Good;omega)]
  have z := project R i j
  unfold mul prod at z;unfold mul prod at w
  simp only [w,Int.mul_sub,sub,right] at z
  unfold mul prod;unfold debt deg at d;omega
theorem shape (i : I) (u : ¬Good R i) (f : far R i≤1) :
    debt R i=1 ∧ act H (debt R) i=2 ∧
    ∃ z, debt R z=1 ∧ i≠z ∧ H i z=0 ∧
      (∀ k, gap R i k=eqI i k+eqI z k+R z k) ∧
      (∀ j, mul R H z j=2-H i j-H z j) := by
  obtain ⟨d,t,a,b,z,e,m⟩ := p.sharp i u f
  have n : i≠z := by
    intro q;subst z
    obtain ⟨k,r⟩ := pick ids (R i) (p.bit i) (by unfold debt deg at d;omega)
    have l : i≠k := by intro t;subst k;rw [p.zero] at r;contradiction
    have w := m k;have := p.toPartial.limit i k l
    have y : 0≤outlay R i k := by
      unfold outlay;split
      · omega
      · exact Int.mul_nonneg (p.toPartial.positive _ _) (p.toPartial.capacity _).1
    have : eqI i k=0 := if_neg l;omega
  have x := p.lonely i d a z n (by unfold Good;omega)
  have l : ∀ j, H i j+act H (outlay R i) j+mul R H z j=2 := by
    intro j;have r := p.rowGap i d b j
    have y : S ids.ls (fun k => outlay R i k*H k j)=act H (outlay R i) j := by
      unfold act;congr 1;funext k;rw [HS k j,Int.mul_comm]
    unfold mul prod at r ⊢
    simp only [m,Int.add_mul,add,delta,y] at r;exact r
  have nnO : ∀ k, 0≤outlay R i k := by
    intro k;unfold outlay;split
    · omega
    · exact Int.mul_nonneg (p.toPartial.positive _ _) (p.toPartial.capacity _).1
  have h := mono ids.ls (fun k => H z k*outlay R i k)
    (fun k => outlay R i k+eqI z k*outlay R i k) (by
      intro k _;dsimp only;by_cases y : z=k
      · subst k;rw [Hdiag,show eqI z z=1 from if_pos rfl];omega
      have := p.bound z k y;have := p.bit z k;have := p.toPartial.mulPos z k
      have := Int.mul_le_mul_of_nonneg_right (show H z k≤1 by omega) (nnO k)
      rw [show eqI z k=0 from if_neg y];omega)
  rw [add,delta] at h
  have z0 : mul R H z z=0 := by
    have := p.cap z z;rw [Hdiag] at this
    have : 0≤mul R H z z := by
      apply nn;intro k _;rcases p.bit z k with w|w <;> simp [w,Hpos]
    omega
  have c := l z;rw [x,z0] at c;unfold act at c;unfold tax at t
  have o : eqI z=outlay R i := extSum ids _ _ (by
    intro k;by_cases y : z=k
    · subst k;rw [show eqI z z=1 from if_pos rfl];omega
    · rw [show eqI z k=0 from if_neg y];exact nnO k) (by rw [deltaOne,t])
  refine ⟨d,a,z,e,n,x,by rw [o];exact m,?_⟩
  intro j;have z1 := l j;rw [← o] at z1
  have w : act H (eqI z) j=H z j := by
    unfold act;simp only [Int.mul_comm (H j _),delta];exact HS j z
  rw [w] at z1;omega
#print axioms shape
def slack (R : Mat) (i j : I) := 2-H i j-mul R H i j
theorem colS (i : I) : S ids.ls (fun j => slack R j i)=act H (debt R) i := by
  have a : S ids.ls (fun j => H j i)=16 := by
    simp only [show ∀ j, H j i=H i j from fun j => HS j i];exact hdeg i
  have b : (fun j => H i j*debt R j)=(fun j => 7*H j i-deg R j*H j i) := by
    funext j;rw [HS i j,debt,Int.mul_sub,Int.mul_comm _ 7,Int.mul_comm _ (deg R j)]
  unfold slack act;rw [sub,sub,constant,countIds,a,productSum _ _ p.sym,b,sub,scale,a];omega
theorem mirror (i j : I) : mul H (slack R) i j=mul H (slack R) j i := by
  have a : ∀ x y, mul H (slack R) x y=16*2-(8*H x y+2)-mul H (mul R H) x y := by
    intro x y;rw [← hSquare x y]
    unfold mul prod slack;simp only [Int.mul_sub,sub,right,hdeg];rfl
  have b : mul H (mul R H) i j=mul H (mul R H) j i := by
    have l : mul H (mul R H) i j=mul (mul H R) H i j := (assoc ids H R H i j).symm
    rw [l];unfold mul prod;congr 1;funext k
    have t := trans HS p.sym i k;unfold mul prod at t;rw [t,HS k j,Int.mul_comm]
  rw [a,a,b,HS i j]
theorem reverseCap (i z : I) (d : debt R i=1) (a : act H (debt R) i=2)
    (x : H i z=0) (y : ∀ j, mul R H z j=2-H i j-H z j) (j : I) :
    mul R H i j=2-H i j-H z j := by
  have t : (fun k => slack R k i)=(fun k => eqI z k*2) := by
    symm;apply extSum ids
    · intro k;by_cases n : z=k
      · subst k;unfold slack;rw [y,Hdiag,HS z i,x,show eqI z z=1 from if_pos rfl];omega
      · rw [show eqI z k=0 from if_neg n];unfold slack;have := p.cap k i;omega
    · rw [right,deltaOne,p.colS,a];decide
  have l : mul H (slack R) i j=2*slack R i j := by
    have b : (fun k => H i k*slack R k j)=(fun k => eqI i k*(2*slack R i j)) := by
      funext k;by_cases n : i=k
      · subst k;rw [Hdiag,show eqI i i=1 from if_pos rfl,Int.one_mul]
      rw [show eqI i k=0 from if_neg n]
      by_cases g : Good R k
      · unfold slack;rw [(p.toPartial.capacity k).2 g];simp
      · rw [p.lonely i d a k n g];simp
    unfold mul prod;rw [b,right,deltaOne,Int.one_mul]
  rw [p.mirror] at l
  have b : mul H (slack R) j i=H z j*2 := by
    have w : ∀ k, H j k*slack R k i=eqI z k*(H j k*2) := by
      intro k;rw [show slack R k i=eqI z k*2 from congrFun t k,Int.mul_left_comm]
    unfold mul prod;simp only [w,delta];rw [HS j z]
  rw [b] at l;unfold slack at l;omega
end Board
structure Link (R : Mat) (x z : I) : Prop extends Partial R where
  ne : x≠z
  absent : R x z=0
  openRow : ∀ j, mul R H x j=2-H x j-H z j
  openCol : ∀ j, mul R H z j=2-H z j-H x j
  empty : H x z=0
  free : ∀ j, R z j=1 → gap R x j=1
  pair : gap R x z=1
namespace Link
variable {R : Mat} {x z : I} (p : Link R x z)
theorem back (p : Link R x z) (j : I) (e : R x j=1) : gap R z j=1 := by
  have n : z≠j := by intro n;subst j;rw [p.absent] at e;contradiction
  have t : H z j=0 := by
    have a := term ids.ls (fun k => R x k*H k z) (by
      intro k _;rcases p.bit x k with w|w <;> simp [w,Hpos]) j (ids.all j)
    have b := p.openRow z;rw [p.empty,Hdiag] at b
    dsimp only at a;rw [e,HS j z] at a;unfold mul prod at b;have := Hpos z j;omega
  have u : R z j=0 := by
    rcases p.bit z j with a|a
    · exact a
    · have := p.free j a
      have m : x≠j := by intro g;subst j;rw [p.zero] at e;contradiction
      have := p.toPartial.limit x j m;omega
  have v : mul R R z j=0 := by
    have b : (fun k => R z k*R k j)=fun _ => 0 := by
      funext k
      rcases p.bit z k with a|a
      · simp [a]
      have f := p.free k a
      have r : x≠k := by intro g;subst k;rw [p.sym,p.absent] at a;contradiction
      have l := term ids.ls (fun w => R x w*R w k) (by
        intro w _;rcases p.bit x w with q|q <;> rcases p.bit w k with s|s <;> simp [q,s])
        j (ids.all j)
      dsimp only at l;rw [e,p.sym j k] at l
      have := p.bit x k;have := p.bit k j;have := Hpos x k
      unfold gap L mul prod at f;rw [show eqI x k=0 from if_neg r] at f
      rw [a];omega
    unfold mul prod;rw [b,constant,Int.mul_zero]
  unfold gap L;rw [v,t,u,show eqI z j=0 from if_neg n];decide
theorem rev (p : Link R x z) : Link R z x where
  toPartial := p.toPartial
  ne := p.ne.symm
  absent := (p.sym z x).trans p.absent
  openRow := p.openCol
  openCol := p.openRow
  empty := (HS z x).trans p.empty
  free := p.back
  pair := (gs p.sym z x).trans p.pair
def put (R : Mat) (x z i j : I) := R i j+eqI x i*eqI z j+eqI z i*eqI x j
theorem swapPut (R : Mat) (x z : I) : put R x z=put R z x := by
  funext i j;unfold put;omega
include p
omit p in
theorem same (i : I) (a : x≠i) (b : z≠i) : put R x z i=R i := by
  funext j;simp [put,eqI,a,b]
theorem atX (j : I) : put R x z x j=R x j+eqI z j := by simp [put,eqI,p.ne.symm]
theorem sy : Sym (put R x z) := by
  intro i j;unfold put;rw [p.sym j i,Int.mul_comm (eqI x j),Int.mul_comm (eqI z j)];omega
theorem bx (j : I) : put R x z x j=0 ∨ put R x z x j=1 := by
  rw [p.atX];by_cases a : z=j
  · subst j;simp [p.absent,eqI]
  · rw [show eqI z j=0 from if_neg a,Int.add_zero];exact p.bit _ _
theorem sx (j : I) : mul (put R x z) H x j=2-H x j := by
  have t := p.openRow j;unfold mul prod at *
  simp only [p.atX,Int.add_mul,add,delta];omega
theorem power (i j : I) (n : i≠j) :
    mul (put R x z) (put R x z) i j=mul R R i j+
      eqI x i*R z j+eqI z i*R x j+eqI x j*R z i+eqI z j*R x i := by
  have b : ∀ k, put R x z i k*put R x z k j=R i k*R k j+
      eqI x i*(eqI z k*R k j)+eqI z i*(eqI x k*R k j)+
      eqI x j*(eqI z k*R k i)+eqI z j*(eqI x k*R k i) := by
    intro k;rw [p.sy k j,p.sym k j,p.sym k i];unfold put
    have no : eqI x i*eqI x j=0 := by
      by_cases w : x=i
      · subst i;simp [eqI,n]
      · simp [eqI,w]
    have nz : eqI z i*eqI z j=0 := by
      by_cases w : z=i
      · subst i;simp [eqI,n]
      · simp [eqI,w]
    by_cases l : z=k
    · subst k;simp only [show eqI x z=0 from if_neg p.ne,show eqI z z=1 from if_pos rfl,
        Int.mul_zero,Int.mul_one,Int.zero_mul,Int.one_mul,Int.add_zero,Int.add_mul,Int.mul_add,no]
      rw [Int.mul_comm (R i z) (eqI x j)]
    by_cases r : x=k
    · subst k;simp only [show eqI z x=0 from if_neg l,show eqI x x=1 from if_pos rfl,
        Int.mul_zero,Int.mul_one,Int.zero_mul,Int.one_mul,Int.add_zero,Int.add_mul,Int.mul_add,nz]
      rw [Int.mul_comm (R i x) (eqI z j)]
    simp [eqI,l,r]
  unfold mul prod;simp only [b,add,scale,delta]
theorem okX (j : I) (n : x≠j) :
    mul (put R x z) (put R x z) x j+put R x z x j+H x j≤1 := by
  rw [p.power x j n,p.atX,p.zero,p.sym z x,p.absent,show eqI x x=1 from if_pos rfl,
    show eqI z x=0 from if_neg p.ne.symm]
  have t : R z j+eqI z j≤gap R x j := by
    by_cases u : z=j
    · subst j;rw [p.zero,p.pair,show eqI z z=1 from if_pos rfl];omega
    rw [show eqI z j=0 from if_neg u]
    rcases p.bit z j with a|a
    · have := p.toPartial.positive x j;omega
    · rw [p.free j a];omega
  unfold gap L at t;rw [show eqI x j=0 from if_neg n] at t;omega
theorem ok (i j : I) (n : i≠j) :
    mul (put R x z) (put R x z) i j+put R x z i j+H i j≤1 := by
  by_cases a : x=i
  · subst i;exact p.okX j n
  by_cases b : z=i
  · subst i;rw [swapPut];exact p.rev.okX j n
  by_cases c : x=j
  · subst j;rw [trans p.sy p.sy,p.sy i x,HS i x];exact p.okX i n.symm
  by_cases d : z=j
  · subst j;rw [trans p.sy p.sy,p.sy i z,HS i z,swapPut];exact p.rev.okX i n.symm
  rw [p.power _ _ n]
  simpa [put,eqI,a,b,c,d] using p.bound i j n
theorem repaired : Partial (put R x z) where
  bit i j := by
    by_cases a : x=i
    · subst i;exact p.bx j
    by_cases b : z=i
    · subst i;rw [swapPut];exact p.rev.bx j
    rw [same i a b];exact p.bit _ _
  sym := p.sy
  zero i := by
    by_cases a : x=i
    · subst i;rw [p.atX,p.zero,show eqI z x=0 from if_neg p.ne.symm];rfl
    by_cases b : z=i
    · subst i;rw [swapPut,p.rev.atX,p.zero,show eqI x z=0 from if_neg p.ne];rfl
    rw [same i a b,p.zero]
  bound := p.ok
  cap i j := by
    by_cases a : x=i
    · subst i;rw [p.sx];omega
    by_cases b : z=i
    · subst i;rw [swapPut,p.rev.sx];omega
    unfold mul prod;rw [same i a b];exact p.cap _ _
omit p in
theorem saved (R : Mat) (x z : I) : mass (put R x z)=mass R-2 := by
  have d : ∀ i, debt (put R x z) i=debt R i-eqI x i-eqI z i := by
    intro i;unfold debt deg put
    rw [add,add,scale,scale,deltaOne,deltaOne];omega
  unfold mass;rw [funext d,sub,sub,deltaOne,deltaOne];omega
end Link
namespace Board
variable {R : Mat} (p : Board R)
include p
theorem forceLink (i : I) (u : ¬Good R i) (f : far R i≤1) : ∃ z, Link R i z := by
  obtain ⟨d,a,z,_,n,x,m,y⟩ := p.shape i u f
  have g := m z
  rw [show eqI i z=0 from if_neg n,show eqI z z=1 from if_pos rfl,p.zero] at g
  have := p.toPartial.limit i z n;have := p.bit i z
  refine ⟨z,p.toPartial,n,by omega,p.reverseCap i z d a x y,?_,x,?_,by omega⟩
  · intro j;rw [y];omega
  · intro j e;have t := m j
    have l : i≠j := by intro q;subst j;rw [p.sym] at e;omega
    have r : z≠j := by intro q;subst j;rw [p.zero] at e;contradiction
    rw [show eqI i j=0 from if_neg l,show eqI z j=0 from if_neg r,e] at t;omega
theorem nine : 9≤mass R := by
  apply Classical.byContradiction;intro n
  obtain ⟨i,u,f⟩ := p.hard (by omega)
  obtain ⟨z,r⟩ := p.forceLink i u f
  obtain ⟨k,_,w⟩ := r.repaired.localBound
  have := r.repaired.farPos k;rw [Link.saved] at w;omega
#print axioms nine
def half (R : Mat) (i j : I) : Int := if i.val<j.val then R i j else 0
def edges (R : Mat) := S ids.ls (fun i => S ids.ls (half R i))
theorem twice : mass R=448-2*edges R := by
  have a : R=(fun i j => half R i j+half R j i) := by
    funext i j;unfold half;by_cases t : i=j
    · subst j;simp [p.zero]
    have ne : i.val≠j.val := fun w => t (Fin.ext w)
    by_cases e : i.val<j.val
    · simp [e,show ¬ j.val<i.val by omega]
    · simp [e,show j.val<i.val by omega,p.sym i j]
  have z := congrArg (fun B : Mat => S ids.ls (fun i => S ids.ls (B i))) a
  dsimp only at z
  simp only [add] at z
  rw [swap ids.ls ids.ls (fun i j => half R j i)] at z
  change S ids.ls (fun i => S ids.ls (R i))=edges R+edges R at z
  unfold mass debt deg;rw [sub,constant,countIds,z];omega
theorem bound219 : 10≤mass R ∧ edges R≤219 := by
  have := p.nine;have := p.twice;omega
#print axioms bound219
end Board
structure Packing (R : Mat) : Prop where
  bit : ∀ i j, R i j=0 ∨ R i j=1
  sym : Sym R
  zero : ∀ i, R i i=0
  bound : ∀ i j, i≠j → mul R R i j+R i j+H i j≤1
namespace Packing
variable {R : Mat} (p : Packing R)
include p
theorem share (i j : I) (d : H i j≥1) : R i j=0 ∧ (i≠j → mul R R i j=0) := by
  by_cases n : i=j
  · subst j;simp [p.zero]
  have l : 0≤mul R R i j := by
    apply nn;intro k _;rcases p.bit i k with a|a <;> rcases p.bit k j with b|b <;> simp [a,b]
  have := p.bound i j n;have := p.bit i j;omega
theorem aim (v : I → Nat) (h : ∀ i j, v i=v j → 1≤H i j) (i j : I) :
    0≤miss R v i j := by
  by_cases n : v i=v j
  · have t : (fun k => R i k*X v k j)=(fun _ => 0) := by
      funext k;by_cases e : v k=v j
      · simp [(p.share i k (h i k (n.trans e.symm))).1]
      · simp [X,eqI,e]
    unfold miss mul prod;rw [t,constant];simp [X,eqI,n]
  have t : mul R (X v) i j≤1 := by
    apply Classical.byContradiction;intro g
    have z : ∀ k, R i k*X v k j=0 ∨ R i k*X v k j=1 := by
      intro k;rcases p.bit i k with a|a <;> unfold X eqI <;> split <;> simp [a]
    obtain ⟨k,l,d,a,b⟩ := two ids _ z (Int.lt_of_not_ge g)
    have facts : ∀ u, R i u*X v u j=1 → R i u=1 ∧ v u=v j := by
      intro u f;by_cases e : v u=v j
      · simpa [X,eqI,e] using f
      · simp [X,eqI,e] at f
    obtain ⟨y,r⟩ := facts k a
    obtain ⟨w,s⟩ := facts l b
    have f := (p.share k l (h k l (r.trans s.symm))).2 d
    have c := term ids.ls (fun m => R k m*R m l) (by
      intro m _;rcases p.bit k m with u|u <;> rcases p.bit m l with o|o <;> simp [u,o]) i (ids.all i)
    dsimp only at c;rw [p.sym k i,y,w] at c;unfold mul prod at f;omega
  unfold miss;rw [show X v i j=0 from if_neg n];omega
theorem board : Board R := by
  have a : Axis R om := ⟨fun i => (stripe i).1,rp,p.aim om (by
    intro i j e;unfold H;rw [show eqI (om i) (om j)=1 from if_pos e];have := diagonal (ht i) (ht j);omega)⟩
  have b : Axis R ht := ⟨fun i => (stripe i).2,cp,p.aim ht (by
    intro i j e;unfold H;rw [show eqI (ht i) (ht j)=1 from if_pos e];have := diagonal (om i) (om j);omega)⟩
  exact ⟨⟨p.bit,p.sym,p.zero,p.bound,fun i j => by
    have := a.pos i j;have := b.pos i j;have := join R i j;omega⟩,a,b⟩
theorem stability (m : mass R≤10) (i : I) (g : ¬Good R i) : 2≤far R i := by
  apply Classical.byContradiction;intro n
  obtain ⟨z,u⟩ := p.board.forceLink i g (by omega)
  let h := u.repaired
  have e : Packing (Link.put R i z) := ⟨h.bit,h.sym,h.zero,h.bound⟩
  have t := e.board.bound219.1;rw [Link.saved] at t;omega
#print axioms stability
end Packing
namespace Table
open Boundary
variable {V W : Type} {p : Boundary V W} {A : Matrix V} (g : Table p)
theorem pack (h : p.Full A) : Packing (g.mat A) := by
  refine ⟨fun i j => h.bitA _ _,fun i j => h.sym _ _,fun i => h.zero _,?_⟩
  · intro i j n
    have a := h.path (g.line i) (g.line j)
    rw [show eqI (g.line i) (g.line j)=0 from if_neg (fun e => n (g.inj i j e))] at a
    have b := injectSum p.lines g.line g.inj (fun v => A (g.line i) v*A (g.line j) v) (by
      intro v;rcases h.bitA (g.line i) v with l|l <;> rcases h.bitA (g.line j) v with m|m <;> simp [l,m])
    have := g.overlap i j n;dsimp only at b;have := h.sym (g.line i) (g.line j)
    unfold mat mul prod;simp only [show ∀ k, A (g.line k) (g.line j)=A (g.line j) (g.line k) from fun k => h.sym _ _]
    omega
theorem localCeiling (h : p.Full A) : 10≤mass (g.mat A) ∧ Board.edges (g.mat A)≤219 :=
  (g.pack h).board.bound219
#print axioms localCeiling
end Table
end Grid
namespace Grid
open Boundary
variable {V W : Type} {p : Boundary V W} {A : Matrix V}
def meet (p : Boundary V W) (i j : V) := S p.points.ls (fun w => p.C i w*p.C j w)
structure Axes (p : Boundary V W) extends Table p where
  u : V
  z : V
  distinct : u≠z
  skew : meet p u z=0
  first : ∀ i, meet p u (line i)=1
  second : ∀ i, meet p z (line i)=1
namespace Axes
variable (g : Axes p)
def q (v : V) := meet p g.u v+meet p g.z v
def b (A : Matrix V) (v : V) := S ids.ls (fun i => A (g.line i) v)
def t (A : Matrix V) (v : V) := A g.u v+A g.z v
def c (A : Matrix V) (v : V) := A g.u v*A g.z v
def a (v : V) := eqI g.u v+eqI g.z v
def inGrid (v : V) := ∃ i, g.line i=v
def mark (v : V) := S ids.ls (fun i => eqI (g.line i) v)
def D (A : Matrix V) := S ids.ls (fun i => deg (g.mat A) i)
theorem marking (v : V) : g.mark v=if g.inGrid v then 1 else 0 := by
  by_cases h : g.inGrid v
  · rw [if_pos h];obtain ⟨i,rfl⟩ := h
    have e : (fun j => eqI (g.line j) (g.line i))=eqI i := by
      funext j;by_cases n : j=i
      · subst j;simp [eqI]
      · simp [eqI,n,Ne.symm n,show g.line j≠g.line i from fun t => n (g.inj _ _ t)]
    unfold mark;rw [e,deltaOne]
  · rw [if_neg h];have e : ∀ i, eqI (g.line i) v=0 := fun i => if_neg (fun r => h ⟨i,r⟩)
    unfold mark;simp only [e,constant,Int.mul_zero]
theorem markSum (f : V → Int) :
    S p.lines.ls (fun v => g.mark v*f v)=S ids.ls (fun i => f (g.line i)) := by
  unfold mark;simp only [← right];rw [swap];simp only [delta]
theorem qLine (i : I) : g.q (g.line i)=2 := by unfold q;rw [g.first,g.second];decide
theorem meetSym (i j : V) : meet p i j=meet p j i := by
  unfold meet;congr 1;funext w;rw [Int.mul_comm]
theorem meetPos (i j : V) : 0≤meet p i j := by
  apply nn;intro w _;rcases p.binary i w with a|a <;> rcases p.binary j w with b|b <;> simp [a,b]
variable (h : p.Full A)
include h
theorem onDiag (i : V) : meet p i i=8 := by
  have w := h.path i i;rw [show eqI i i=1 from if_pos rfl,h.zero] at w
  have e : (fun k => A i k*A i k)=A i := by
    funext k;rcases h.bitA i k with a|a <;> simp [a]
  rw [e,h.regular] at w;unfold meet;omega
theorem weight8 (i : V) : S p.points.ls (p.C i)=8 := by
  have e : (fun w => p.C i w*p.C i w)=p.C i := by
    funext w;rcases p.binary i w with a|a <;> simp [a]
  have r := onDiag h i;unfold meet at r;rwa [e] at r
theorem small (i j : V) (n : i≠j) : meet p i j≤1 := by
  have w := h.path i j;rw [show eqI i j=0 from if_neg n] at w
  have z := nn p.lines.ls (fun k => A i k*A j k) (by
    intro k _;rcases h.bitA i k with a|a <;> rcases h.bitA j k with b|b <;> simp [a,b])
  have := h.bitA i j;unfold meet;omega
theorem pairCol (w r : W) (n : w≠r) : S p.lines.ls (fun i => p.C i w*p.C i r)≤1 := by
  apply Classical.byContradiction;intro t
  have b : ∀ i, p.C i w*p.C i r=0 ∨ p.C i w*p.C i r=1 := by
    intro i;rcases p.binary i w with x|x <;> rcases p.binary i r with y|y <;> simp [x,y]
  obtain ⟨i,j,d,a,c⟩ := two p.lines _ b (Int.lt_of_not_ge t)
  have f : ∀ k, p.C k w*p.C k r=1 → p.C k w=1 ∧ p.C k r=1 := by
    intro k e;rcases p.binary k w with x|x <;> rcases p.binary k r with y|y <;> simp [x,y] at e ⊢
  have z := atLeastTwo p.points (fun u => p.C i u*p.C j u) (by
    intro u;rcases p.binary i u with x|x <;> rcases p.binary j u with y|y <;> simp [x,y])
    w r n (by dsimp only;rw [(f i a).1,(f j c).1];decide) (by dsimp only;rw [(f i a).2,(f j c).2];decide)
  have y := small h i j d;unfold meet at y;omega
theorem axisColumn (i : V) (w : W) (off : p.C i w=0) :
    S p.lines.ls (fun v => p.C v w*meet p i v)≤8 := by
  unfold meet;simp only [← scale];rw [swap,← weight8 h i]
  apply mono;intro r _;dsimp only
  by_cases e : w=r
  · subst r;simp [off,constant]
  · have y := pairCol h w r e
    rcases p.binary i r with a|a <;> simp [a,constant,y]
theorem exhaust : S p.lines.ls (fun v => meet p g.u v*meet p g.z v)≤64 := by
  have e : ∀ w, p.C g.u w=1 → p.C g.z w=0 := by
    intro w r;have z := term p.points.ls (fun t => p.C g.u t*p.C g.z t) (by
      intro t _;rcases p.binary g.u t with a|a <;> rcases p.binary g.z t with b|b <;> simp [a,b])
      w (p.points.all _)
    dsimp only at z;rw [r] at z;have := g.skew;unfold meet at this;have := p.binary g.z w;omega
  change S p.lines.ls (fun v => S p.points.ls (fun w => p.C g.u w*p.C v w)*meet p g.z v)≤_
  simp only [← right,Int.mul_assoc];rw [swap]
  have b := mono p.points.ls (fun w => S p.lines.ls (fun i => p.C g.u w*(p.C i w*meet p g.z i)))
    (fun w => p.C g.u w*8) (by
      intro w _;dsimp only;rcases p.binary g.u w with a|a
      · simp [a,constant]
      · simpa [a] using axisColumn h g.z w (e w a))
  rw [right,weight8 h] at b;exact b
theorem qSmall (v : V) (n : ¬g.inGrid v) (u : v≠g.u) (z : v≠g.z) : g.q v=0 ∨ g.q v=1 := by
  have low : ∀ k, g.mark k≤meet p g.u k*meet p g.z k := by
    intro k;rw [g.marking];split
    · next e => obtain ⟨i,rfl⟩ := e;rw [g.first,g.second];decide
    · exact Int.mul_nonneg (meetPos ..) (meetPos ..)
  have b := g.markSum (fun _ => 1);simp only [Int.mul_one,constant,countIds] at b
  change S p.lines.ls g.mark=64 at b
  have x := g.exhaust h
  have r := mono p.lines.ls _ _ (fun k _ => low k)
  have t := congrFun (extSum p.lines _ _ low (by omega)) v
  rw [g.marking,if_neg n] at t
  have := small h _ _ u.symm;have := small h _ _ z.symm
  have := meetPos (p:=p) g.u v;have := meetPos (p:=p) g.z v
  have e := Int.mul_eq_zero.mp t.symm
  unfold q;omega
theorem anchor (i : V) (t : ∀ k, meet p i (g.line k)=1) (k : I) :
    i≠g.line k ∧ A i (g.line k)=0 ∧ ∀ v, A i v=1 → A (g.line k) v=0 := by
  have n : i≠g.line k := by intro x;have l := t k;rw [← x,onDiag h] at l;contradiction
  have w := h.path i (g.line k)
  change _+_+meet p i (g.line k)=_ at w
  rw [t,show eqI i (g.line k)=0 from if_neg n] at w
  have b : ∀ v ∈ p.lines.ls, 0≤A i v*A (g.line k) v := by
    intro v _;rcases h.bitA i v with a|a <;> rcases h.bitA (g.line k) v with c|c <;> simp [a,c]
  have := nn p.lines.ls _ b;have := h.bitA i (g.line k)
  refine ⟨n,by omega,?_⟩
  intro v e;have z := term p.lines.ls _ b v (p.lines.all _)
  rw [e] at z;have := h.bitA (g.line k) v;omega
theorem bzero (v : V) (w : g.t A v≠0) : g.b A v=0 := by
  have e : ∀ k, A (g.line k) v=0 := by
    intro k;unfold t at w
    rcases h.bitA g.u v with a|a
    · exact (g.anchor h _ g.second k).2.2 v (by have := h.bitA g.z v;omega)
    · exact (g.anchor h _ g.first k).2.2 v a
  unfold b;simp only [e,constant,Int.mul_zero]
theorem rowQ (i j : V) :
    S p.lines.ls (fun v => A i v*meet p j v)=8-meet p j i := by
  unfold meet;simp only [← scale];rw [swap]
  have e : ∀ w, S p.lines.ls (fun v => A i v*(p.C j w*p.C v w))=
      p.C j w-p.C j w*p.C i w := by
    intro w;simp only [Int.mul_left_comm (A i _) (p.C j w),scale]
    have a := h.spread i w
    rcases p.binary j w with t|t <;> rw [t] <;> omega
  simp only [e,sub,weight8 h]
theorem response (i : V) : S p.lines.ls (fun v => A i v*g.q v)=16-g.q i := by
  unfold q;simp only [Int.mul_add,add,rowQ h];omega
theorem qAxes : g.q g.u=8 ∧ g.q g.z=8 := by
  unfold q;rw [meetSym g.z g.u,g.skew,onDiag h,onDiag h];decide
theorem qSum (size : p.lines.ls.length=2850) : S p.lines.ls g.q=912 := by
  have z := congrArg (S p.lines.ls) (funext (g.response h))
  rw [swap,sub,constant,size] at z
  have a : ∀ v, S p.lines.ls (fun i => A i v*g.q v)=49*g.q v := by
    intro v;simp only [show ∀ i, A i v=A v i from fun i => h.sym i v,right,h.regular]
  simp only [a,scale] at z;omega
theorem bSum : S p.lines.ls (g.b A)=3136 := by
  unfold b;rw [swap];simp only [h.regular,constant,countIds];decide
theorem bq : S p.lines.ls (fun v => g.b A v*g.q v)=896 := by
  unfold b;simp only [← right];rw [swap];simp only [g.response h,g.qLine,constant,countIds];decide
theorem tSum : S p.lines.ls (g.t A)=98 := by
  unfold t;rw [add,h.regular,h.regular];decide
theorem tq : S p.lines.ls (fun v => g.t A v*g.q v)=16 := by
  unfold t;simp only [Int.add_mul,add,g.response h,(g.qAxes h).1,(g.qAxes h).2];decide
theorem cSum : S p.lines.ls (g.c A)=1-A g.u g.z := by
  have w := h.path g.u g.z
  change S p.lines.ls (g.c A)+_+meet p g.u g.z=_ at w
  rw [g.skew,show eqI g.u g.z=0 from if_neg g.distinct] at w;omega
theorem atSum : S p.lines.ls (fun v => g.a v*g.t A v)=2*A g.u g.z := by
  unfold a;simp only [Int.add_mul,add,delta];unfold t;rw [h.zero,h.zero,h.sym g.z g.u];omega
theorem bm : S p.lines.ls (fun v => g.mark v*g.b A v)=g.D A := by
  rw [markSum];unfold b D deg Table.mat;congr 1;funext i;congr 1;funext j;exact h.sym _ _
theorem traceRow (i j : I) : S p.lines.ls (fun v => A (g.line i) v*A (g.line j) v)≤
    56*eqI i j+1-H i j-6*eqI i j-g.mat A i j := by
  have w := h.path (g.line i) (g.line j)
  change _+_+meet p (g.line i) (g.line j)=_ at w
  unfold Table.mat
  by_cases n : i=j
  · subst j;rw [onDiag h,show eqI (g.line i) (g.line i)=1 from if_pos rfl] at w
    rw [Hdiag,show eqI i i=1 from if_pos rfl];omega
  have t : H i j≤meet p (g.line i) (g.line j) := g.toTable.overlap i j n
  rw [show eqI (g.line i) (g.line j)=0 from if_neg (fun x => n (g.inj _ _ x))] at w
  rw [show eqI i j=0 from if_neg n];omega
theorem traceUpper : S p.lines.ls (fun v => g.b A v*g.b A v)≤6272-g.D A := by
  have e : ∀ i, S p.lines.ls (fun v => A (g.line i) v*g.b A v)≤98-deg (g.mat A) i := by
    intro i;unfold b;simp only [← scale];rw [swap]
    have a := mono ids.ls _ _ (fun j _ => g.traceRow h i j)
    rw [sub,sub,sub,add,scale,deltaOne,constant,countIds,hdeg,scale,deltaOne] at a
    change _≤_ - S ids.ls (g.mat A i) at a
    exact a
  have a := mono ids.ls _ _ (fun i _ => e i)
  rw [sub,constant,countIds] at a
  have u : (fun v => g.b A v*g.b A v)=(fun v => S ids.ls (fun i => A (g.line i) v*g.b A v)) := by
    funext v;rw [right];rfl
  rw [u,swap];exact a
omit h in
theorem consecutive (x : Int) : 0≤x*(x-1) := by
  by_cases e : 1≤x
  · exact Int.mul_nonneg (by omega) (by omega)
  have t := Int.mul_nonneg (show 0≤ -x by omega) (show 0≤ -(x-1) by omega)
  simpa [Int.neg_mul,Int.mul_neg] using t
def bill (A : Matrix V) (v : V) :=
  3*g.b A v-2+2*g.q v-2*(g.b A v*g.q v)+2*g.t A v-2*g.c A v-
  2*(g.t A v*g.q v)-14*g.a v+14*(g.a v*g.t A v)+12*(g.mark v*g.b A v)-32*g.mark v
theorem bAxis (i : V) (z : ∀ k, meet p i (g.line k)=1) : g.b A i=0 := by
  have e : ∀ k, A (g.line k) i=0 := fun k => (h.sym _ _).trans (g.anchor h i z k).2.1
  unfold b;simp only [e,constant,Int.mul_zero]
theorem minor (v : V) : g.bill A v≤g.b A v*g.b A v := by
  unfold bill;rw [g.marking]
  by_cases n : g.inGrid v
  · rw [if_pos n];obtain ⟨i,rfl⟩ := n
    obtain ⟨r,a,_⟩ := g.anchor h _ g.first i
    obtain ⟨s,b,_⟩ := g.anchor h _ g.second i
    have w := consecutive (g.b A (g.line i)-5)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (g.b A _) 5] at w
    rw [g.qLine];unfold Axes.a t c
    rw [show eqI g.u (g.line i)=0 from if_neg r,show eqI g.z (g.line i)=0 from if_neg s,a,b]
    omega
  rw [if_neg n]
  by_cases x : v=g.u
  · subst v;rw [(g.qAxes h).1,g.bAxis h _ g.first];unfold a t c
    simp only [eqI,g.distinct.symm,if_true,if_false,h.zero];omega
  by_cases y : v=g.z
  · subst v;rw [(g.qAxes h).2,g.bAxis h _ g.second];unfold a t c
    simp only [eqI,g.distinct,if_true,if_false,h.zero];omega
  have z : g.a v=0 := by simp [a,eqI,Ne.symm x,Ne.symm y]
  rw [z]
  have d : 0≤g.c A v := by
    unfold c;rcases h.bitA g.u v with a|a <;> rcases h.bitA g.z v with b|b <;> simp [a,b]
  rcases g.qSmall h v n x y with e|e
  · rw [e]
    by_cases w : g.t A v=0
    · have r := consecutive (g.b A v-1)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_one,Int.one_mul] at r;omega
    · rw [g.bzero h v w];unfold t c
      rcases h.bitA g.u v with a|a <;> rcases h.bitA g.z v with b|b <;> rw [a,b] <;> decide
  · rw [e];have z := consecutive (g.b A v);rw [Int.mul_sub,Int.mul_one] at z;omega
theorem traceLower (size : p.lines.ls.length=2850) :
    1826+30*A g.u g.z+12*g.D A≤S p.lines.ls (fun v => g.b A v*g.b A v) := by
  have r := mono p.lines.ls _ _ (fun v _ => g.minor h v)
  have b := g.markSum (fun _ => 1);simp only [Int.mul_one,constant,countIds] at b
  change S p.lines.ls g.mark=64 at b
  have z : S p.lines.ls g.a=2 := by unfold a;rw [add,deltaOne,deltaOne];decide
  unfold bill at r
  simp only [sub,add,scale,constant,size,g.bSum h,g.qSum h size,g.bq h,g.tSum h,
    g.cSum h,g.tq h,z,g.atSum h,g.bm h,b] at r
  omega
theorem globalBound (size : p.lines.ls.length=2850) :
    Board.edges (g.mat A)≤171-2*A g.u g.z ∧ 106+4*A g.u g.z≤mass (g.mat A) := by
  have := g.traceUpper h;have := g.traceLower h size
  have e : mass (g.mat A)=448-g.D A := by
    unfold mass debt;rw [sub,constant,countIds];rfl
  have := (g.toTable.pack h).board.twice;have := h.bitA g.u g.z;omega
#print axioms globalBound
def waste (A : Matrix V) (v : V) := g.b A v*g.b A v-g.bill A v
theorem budget (size : p.lines.ls.length=2850) :
    S p.lines.ls (g.waste A)+26*Board.edges (g.mat A)+30*A g.u g.z≤4446 := by
  have r : S p.lines.ls (g.bill A)=1826+30*A g.u g.z+12*g.D A := by
    have b := g.markSum (fun _ => 1);simp only [Int.mul_one,constant,countIds] at b
    change S p.lines.ls g.mark=64 at b
    have z : S p.lines.ls g.a=2 := by unfold a;rw [add,deltaOne,deltaOne];decide
    unfold bill
    simp only [sub,add,scale,constant,size,g.bSum h,g.qSum h size,g.bq h,g.tSum h,
      g.cSum h,g.tq h,z,g.atSum h,g.bm h,b]
    omega
  have e : mass (g.mat A)=448-g.D A := by
    unfold mass debt;rw [sub,constant,countIds];rfl
  have := (g.toTable.pack h).board.twice;have := g.traceUpper h
  unfold waste;rw [sub,r];omega
theorem equality (size : p.lines.ls.length=2850) (n : Board.edges (g.mat A)=171) :
    A g.u g.z=0 ∧ ∀ v, g.waste A v=0 := by
  have y := g.globalBound h size
  have t := h.bitA g.u g.z
  refine ⟨by omega,?_⟩
  intro v
  have r := g.budget h size
  have b : ∀ i ∈ p.lines.ls, 0≤g.waste A i := by intro i _;unfold waste;have := g.minor h i;omega
  have := term p.lines.ls _ b v (p.lines.all v);have := b v (p.lines.all v);omega
omit h in
theorem twoRoots (x k : Int) (z : (x-k)*(x-k-1)=0) : x=k ∨ x=k+1 := by
  have := Int.mul_eq_zero.mp z;omega
theorem gridProfile (size : p.lines.ls.length=2850) (n : Board.edges (g.mat A)=171) (i : I) :
    deg (g.mat A) i=5 ∨ deg (g.mat A) i=6 := by
  have w := (g.equality h size n).2 (g.line i)
  have r : g.b A (g.line i)=deg (g.mat A) i := by
    unfold b deg Table.mat;congr 1;funext k;exact h.sym _ _
  obtain ⟨l,a,_⟩ := g.anchor h _ g.first i
  obtain ⟨k,d,_⟩ := g.anchor h _ g.second i
  unfold waste bill at w
  rw [g.qLine,g.marking,if_pos (show g.inGrid (g.line i) from ⟨i,rfl⟩)] at w
  unfold Axes.a t c at w
  rw [show eqI g.u (g.line i)=0 from if_neg l,show eqI g.z (g.line i)=0 from if_neg k,a,d] at w
  rw [← r]
  apply twoRoots _ 5
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (g.b A _) 5];omega
theorem outsideProfile (size : p.lines.ls.length=2850) (n : Board.edges (g.mat A)=171)
    (v : V) (e : ¬g.inGrid v) (x : v≠g.u) (y : v≠g.z) (z : g.t A v=0) :
    (g.q v=0 ∧ (g.b A v=1 ∨ g.b A v=2)) ∨ (g.q v=1 ∧ (g.b A v=0 ∨ g.b A v=1)) := by
  have w := (g.equality h size n).2 v
  have l : g.a v=0 := by simp [a,eqI,Ne.symm x,Ne.symm y]
  have b : g.c A v=0 := by
    unfold t at z;unfold c
    have := h.bitA g.u v;have := h.bitA g.z v
    rw [show A g.u v=0 by omega];omega
  unfold waste bill at w;rw [g.marking,if_neg e,z,l,b] at w
  rcases g.qSmall h v e x y with r|r
  · refine .inl ⟨r,twoRoots _ 1 ?_⟩
    rw [r] at w;simp only [Int.sub_mul,Int.mul_sub,Int.mul_one,Int.one_mul];omega
  · refine .inr ⟨r,twoRoots _ 0 ?_⟩
    rw [r] at w;simp only [Int.sub_zero,Int.mul_sub,Int.mul_one];omega
theorem sixCount (size : p.lines.ls.length=2850) (n : Board.edges (g.mat A)=171) :
    S ids.ls (fun i => if deg (g.mat A) i=6 then 1 else 0)=22 := by
  have e : (fun i => if deg (g.mat A) i=6 then (1:Int) else 0)=
      (fun i => 2-debt (g.mat A) i) := by
    funext i;unfold debt
    rcases g.gridProfile h size n i with a|a <;> rw [a] <;> decide
  rw [e,sub,constant,countIds]
  have y := (g.toTable.pack h).board.twice;unfold mass at y;omega
#print axioms budget
#print axioms gridProfile
#print axioms outsideProfile
#print axioms sixCount
end Axes
end Grid
namespace Space
open Grid Boundary
abbrev F := Fin 7
def unit (s : F) : F := if s=0 then 0 else s*s*s*s*s
inductive Dir where
  | x (i j : F)
  | y (j : F)
  | z
  deriving DecidableEq
def vec : Dir → F × F × F
  | .x i j => (1,i,j)
  | .y j => (0,1,j)
  | .z => (0,0,1)
def dot (n d : Dir) : F :=
  (vec n).1*(vec d).1+(vec n).2.1*(vec d).2.1+(vec n).2.2*(vec d).2.2
inductive Pt where
  | inf (d : Dir)
  | aff (x y z : F)
  deriving DecidableEq
inductive Ln where
  | inf (n : Dir)
  | aff (d : Dir) (b c : F)
  deriving DecidableEq
def intercept (d : Dir) (x y z : F) : F × F :=
  match d with
  | .x i j => (y-i*x,z-j*x)
  | .y j => (x,z-j*y)
  | .z => (x,y)
def inc : Ln → Pt → Int
  | .inf n,.inf d => if dot n d=0 then 1 else 0
  | .inf _,.aff .. => 0
  | .aff d _ _,.inf e => if d=e then 1 else 0
  | .aff d b c,.aff x y z => if intercept d x y z=(b,c) then 1 else 0
variable (l : Universe Ln) (q : Universe Pt)
def pg : Boundary Ln Pt where
  lines := l
  points := q
  C := inc
  binary i w := by cases i <;> cases w <;> simp only [inc] <;> try split
                   all_goals simp
abbrev B := Fin 8
def small (a : B) : F := ⟨a.val%7,by omega⟩
def up (a : F) : B := ⟨a.val,by omega⟩
def normal (a : B) : Dir := if a=7 then .y 0 else .x (small a) 0
def slope (i : F) : B := if i=0 then 7 else up (0-unit i)
def ray (a : B) : Dir := if a=0 then .y 0 else .x (0-unit (small a)) 0
def axis (b : B) : Pt := if b=7 then .inf .z else .aff 0 0 (small b)
def strand (a b : B) : Ln :=
  if b=7 then .inf (normal a) else .aff (ray a) 0 (small b)
def fst (i : I) : B := ⟨om i,by unfold om;omega⟩
def snd (i : I) : B := ⟨ht i,by unfold ht;omega⟩
def num (a b : B) : I := ⟨8*a.val+b.val,by omega⟩
theorem fstNum (a b : B) : fst (num a b)=a := by
  apply Fin.ext;change (8*a.val+b.val)/8=a.val;omega
theorem sndNum (a b : B) : snd (num a b)=b := by
  apply Fin.ext;change (8*a.val+b.val)%8=b.val;omega
theorem incidenceCheck : ∀ a b d : B,
    inc (strand a b) (.inf (ray d))=ind a.val d.val ∧
    inc (strand a b) (axis d)=ind b.val d.val := by decide +kernel
theorem idI (a b : Nat) : ind a b=eqI a b := by
  by_cases e : a=b <;> simp [ind,eqI,e]
theorem labels (i j : I) :
    inc (strand (fst i) (snd i)) (.inf (ray (fst j)))=eqI (om i) (om j) ∧
    inc (strand (fst i) (snd i)) (axis (snd j))=eqI (ht i) (ht j) :=
  ⟨(incidenceCheck _ _ _).1.trans (idI _ _),(incidenceCheck _ _ _).2.trans (idI _ _)⟩
def grid : Table (pg l q) where
  line i := strand (fst i) (snd i)
  inj i j e := by
    have r := (labels i j).1;have c := (labels i j).2
    rw [e,(labels j j).1] at r;rw [e,(labels j j).2] at c
    have a : om i=om j := by apply Classical.byContradiction;intro z;simp [eqI,z] at r
    have b : ht i=ht j := by apply Classical.byContradiction;intro z;simp [eqI,z] at c
    apply Fin.ext;unfold om at a;unfold ht at b;omega
  row i := .inf (ray (fst i))
  col i := axis (snd i)
  x i j := (labels i j).1
  y i j := (labels i j).2
def top : Ln := .inf .z
def pole : Ln := .aff .z 0 0
theorem axes : ∀ a b : B, inc top (.inf (ray a))=1 ∧ inc pole (axis b)=1 := by decide +kernel
theorem disjoint : meet (pg l q) top pole=0 := by
  have t : (fun w => inc top w*inc pole w)=fun _ => (0:Int) := by
    funext w;cases w with
    | aff x y z => simp [top,inc]
    | inf d => cases d <;> simp [top,pole,inc,dot,vec] <;> decide
  change S q.ls (fun w => inc top w*inc pole w)=0
  rw [t,constant,Int.mul_zero]
theorem touch {A : Matrix Ln} (h : (pg l q).Full A) (i j : Ln) (n : i≠j)
    (w : Pt) (a : inc i w=1) (b : inc j w=1) : meet (pg l q) i j=1 := by
  have r := term q.ls (fun x => inc i x*inc j x) (by
    intro x _
    have u : inc i x=0 ∨ inc i x=1 := (pg l q).binary _ _
    have v : inc j x=0 ∨ inc j x=1 := (pg l q).binary _ _
    rcases u with u|u <;> rcases v with v|v <;> simp [u,v]) w (q.all w)
  dsimp only at r;rw [a,b] at r
  have z := Axes.small h i j n
  exact Int.le_antisymm z r
def frame {A : Matrix Ln} (h : (pg l q).Full A) : Axes (pg l q) where
  toTable := grid l q
  u := top
  z := pole
  distinct := by decide
  skew := disjoint l q
  first i := by
    apply touch l q h _ _ _ (.inf (ray (fst i))) (axes (fst i) 0).1
    · exact (labels i i).1.trans (if_pos rfl)
    · unfold grid;dsimp only;unfold strand normal;split <;> (try split) <;> simp [top]
  second i := by
    apply touch l q h _ _ _ (axis (snd i)) (axes 0 (snd i)).2
    · exact (labels i i).2.trans (if_pos rfl)
    · unfold grid;dsimp only;unfold strand ray;split <;> (try split) <;> simp [pole]
theorem concrete {A : Matrix Ln} (h : (pg l q).Full A) (size : l.ls.length=2850) :
    Board.edges ((grid l q).mat A)≤171-2*A top pole ∧
    106+4*A top pole≤mass ((grid l q).mat A) :=
  (frame l q h).globalBound h size
#print axioms concrete
end Space
end
end Residue

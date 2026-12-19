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

namespace Comparison
def val (u : Universe V) (A : V → V → Int) (i : V) := S u.ls (A i)
def bc (u : Universe V) (C : V → W → Int) (w : W) := S u.ls (fun i => C i w)
def sq (u : Universe V) (C : V → W → Int) (L : List W) :=
  S L (fun w => bc u C w * bc u C w)
structure Pair (V W : Type) where
  u : Universe V
  nonempty : 0 < u.ls.length
  A : V → V → Int
  B : V → V → Int
  C : V → W → Int
  pts : List W
  front : List W
  parents : List W
  rest : List W
  pc : pts.length=392
  fc : front.length=448
  rc : parents.length=49
  zc : rest.length+u.ls.length=2352
  ab : ∀ i j, A i j=0 ∨ A i j=1
  bb : ∀ i j, B i j=0 ∨ B i j=1
  cb : ∀ i w, C i w=0 ∨ C i w=1
  sa : ∀ i j, A i j=A j i
  sb : ∀ i j, B i j=B j i
  changed : ∀ i, A i≠B i
  pa : ∀ i, S pts (C i)=8
  fa : ∀ i, S front (C i)=8
  ra : ∀ i, S parents (C i)=1
  za : ∀ i, S rest (C i) + val u A i = 40
  equal : ∀ i, S u.ls (A i)=S u.ls (B i)
  mixed : ∀ i w, S u.ls (fun j => A i j*C j w)=S u.ls (fun j => B i j*C j w)
  path : ∀ i j, S u.ls (fun k => A i k*A j k)+A i j+
    S (pts++front++parents++rest) (fun w => C i w*C j w)=56*eqI i j+1
namespace Pair
variable (p : Pair V W)
def out := p.pts++p.front++p.parents++p.rest
def m := (p.u.ls.length:Int)
def d (i : V) := S p.u.ls (p.A i)
def loss (i j : V) := p.A i j*(1-p.B i j)
def gain (i j : V) := p.B i j*(1-p.A i j)
def t (i : V) := S p.u.ls (p.loss i)
def mass := S p.u.ls p.d
def energy := S p.u.ls (fun i => p.d i*p.d i)
theorem app (l r : List W) (f : W → Int) : S (l++r) f=S l f+S r f := by
  induction l with
  | nil => simp [S]
  | cons i l h => change f i + S (l++r) f=f i + S l f+S r f;rw [h,Int.add_assoc]
theorem ext (i : V) : S p.out (p.C i) = 57-p.d i := by
  unfold out;simp only [app,p.pa,p.fa,p.ra]
  have h : S p.rest (p.C i)+p.d i=40 := p.za i
  omega
theorem limit (i : V) : p.d i≤40 := by
  have h : S p.rest (p.C i)+p.d i=40 := p.za i
  have := nn p.rest (p.C i) (by intro w _;have := p.cb i w;omega)
  omega
theorem bal (i : V) (f : V → Int) (h : S p.u.ls (fun j => p.A i j*f j)=
    S p.u.ls (fun j => p.B i j*f j)) :
    S p.u.ls (fun j => p.loss i j*f j)=S p.u.ls (fun j => p.gain i j*f j) := by
  have eq : (fun j => p.loss i j*f j-p.gain i j*f j) =
      (fun j => p.A i j*f j-p.B i j*f j) := by
    funext j;unfold loss gain
    rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b]
  have r := congrArg (S p.u.ls) eq;rw [sub,sub,h] at r;omega
theorem gainSum (i : V) : S p.u.ls (p.gain i)=p.t i := by
  have z := p.bal i (fun _ => 1) (by simpa using p.equal i)
  simpa only [Int.mul_one,t] using z.symm
theorem lb (i j : V) : p.loss i j=0 ∨ p.loss i j=1 := by
  unfold loss;rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b]
theorem gb (i j : V) : p.gain i j=0 ∨ p.gain i j=1 := by
  unfold gain;rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b]
theorem exist (i : V) : ∃ j, p.loss i j=1 := by
  apply Classical.byContradiction;intro n
  apply p.changed i
  apply extSum p.u _ _ _ (p.equal i)
  intro j
  have r : p.loss i j≠1 := fun h => n ⟨j,h⟩
  unfold loss at r
  rcases p.ab i j with a|a <;> rcases p.bb i j with b|b <;> simp [a,b] at r ⊢
theorem simple (i j : V) (n : i≠j) :
    S p.out (fun w => p.C i w*p.C j w) ≤ 1 := by
  have z := p.path i j;rw [show eqI i j=0 from if_neg n] at z
  have := nn p.u.ls (fun k => p.A i k*p.A j k) (by
    intro k _;rcases p.ab i k with a|a <;> rcases p.ab j k with b|b <;> simp [a,b])
  have := p.ab i j;unfold out;omega
theorem price (i j : V) (e : p.loss i j=1) : 57≤p.t i+p.d j := by
  have r := mono p.out (fun w => p.C j w*p.C j w)
    (fun w => p.C j w*S p.u.ls (fun k => p.gain i k*p.C k w)) (by
      intro w _;exact Int.mul_le_mul_of_nonneg_left (by
        have b := p.bal i (fun k => p.C k w) (p.mixed i w)
        have l := term p.u.ls (fun k => p.loss i k*p.C k w) (by
          intro k _;rcases p.lb i k with a|a <;> rcases p.cb k w with c|c <;> simp [a,c]) j (p.u.all j)
        rw [b] at l;simpa [e] using l) (by have := p.cb j w;omega))
  have same : (fun w => p.C j w*p.C j w)=p.C j := by
    funext w;rcases p.cb j w with a|a <;> simp [a]
  have comm : ∀ w k, p.C j w*(p.gain i k*p.C k w)=p.gain i k*(p.C j w*p.C k w) :=
    fun _ _ => Int.mul_left_comm _ _ _
  rw [same,p.ext] at r
  simp only [← scale,comm] at r
  rw [swap] at r;simp only [scale] at r
  have up := mono p.u.ls (fun k => p.gain i k*S p.out (fun w => p.C j w*p.C k w)) (p.gain i) (by
    intro k _
    rcases p.gb i k with a|a
    · simp [a]
    have d : j≠k := by
      intro q;subst k;unfold gain at a;unfold loss at e
      rcases p.ab i j with b|b <;> simp [b] at a e
    simpa only [a,Int.one_mul] using p.simple j k d)
  rw [p.gainSum] at up;omega
theorem bounds (i : V) : 17 ≤ p.t i ∧ p.t i ≤ p.d i ∧ p.d i ≤ 40 := by
  obtain ⟨j,e⟩ := p.exist i
  have := p.price i j e;have := p.limit j
  refine ⟨by omega,?_,p.limit i⟩
  apply mono;intro k _
  unfold loss;rcases p.ab i k with a|a <;> rcases p.bb i k with b|b <;> simp [a,b]
theorem surplus : 0 ≤ S p.u.ls (fun i => p.t i*(p.t i+p.d i-57)) := by
  have h := nn p.u.ls (fun i => S p.u.ls (fun j =>
      p.loss i j*(p.t i-57)+p.loss j i*p.d j)) (by
    intro i _;apply nn;intro j _
    have s : p.loss j i=p.loss i j := by unfold loss;rw [p.sa j i,p.sb j i]
    rw [s];rcases p.lb i j with r|r
    · simp [r]
    · have := p.price i j r;rw [r];omega)
  simp only [add,right] at h
  rw [swap p.u.ls p.u.ls (fun i j => p.loss j i*p.d j)] at h
  simp only [right] at h
  have q : ∀ i, p.t i*(p.t i+p.d i-57)=p.t i*(p.t i-57)+p.t i*p.d i := by
    intro i;rw [show p.t i+p.d i-57=p.t i-57+p.d i by omega,Int.mul_add]
  simp only [q,add];exact h
theorem columnTotal (l : List W) : S l (bc p.u p.C)=S p.u.ls (fun i => S l (p.C i)) := by
  unfold bc;rw [swap]
theorem sizes :
    S p.pts (bc p.u p.C)=8*p.m ∧ S p.front (bc p.u p.C)=8*p.m ∧
    S p.parents (bc p.u p.C)=p.m ∧ S p.rest (bc p.u p.C)=40*p.m-p.mass := by
  have q : ∀ i, S p.rest (p.C i)=40-p.d i := by
    intro i;have h : S p.rest (p.C i)+p.d i=40 := p.za i;omega
  simp only [p.columnTotal,p.pa,p.fa,p.ra,q,sub,constant,m,mass]
  omega
theorem gram :
    p.energy + p.mass + sq p.u p.C p.pts + sq p.u p.C p.front +
    sq p.u p.C p.parents + sq p.u p.C p.rest = p.m*(p.m+56) := by
  have h := congrArg (S p.u.ls) (funext fun i =>
    congrArg (S p.u.ls) (funext fun j => p.path i j))
  have c : ∀ k, S p.u.ls (fun j => p.A j k)=p.d k := by
    intro k;exact congrArg _ (funext fun j => p.sa j k)
  have one : ∀ i, S p.u.ls (eqI i)=1 := deltaOne p.u
  have inner : ∀ i, S p.u.ls (fun j => S p.u.ls (fun k => p.A i k*p.A j k)) =
      S p.u.ls (fun k => p.A i k*p.d k) := by
    intro i;rw [swap];simp only [scale,c]
  have outer : ∀ i, S p.u.ls (fun j => S p.out (fun w => p.C i w*p.C j w)) =
      S p.out (fun w => p.C i w*bc p.u p.C w) := by
    intro i;rw [swap];simp only [scale,bc]
  unfold out at outer
  simp only [add,inner,outer,scale,one,constant] at h
  rw [swap p.u.ls p.u.ls (fun i k => p.A i k*p.d k),
    swap p.u.ls _ (fun i w => p.C i w*bc p.u p.C w)] at h
  simp only [right,c,app,bc] at h
  unfold energy mass sq m
  simp only [Int.mul_add,Int.mul_one,bc] at h ⊢
  unfold d at h ⊢
  omega
theorem step (x l : Int) : (2*l+1)*x-l*(l+1) ≤ x*x := by
  have h : 0≤(x-l)*(x-l-1) := by
    by_cases a : x≤l
    · have := Int.mul_nonneg (show 0≤l-x by omega) (show 0≤l+1-x by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul] at this ⊢;omega
    · exact Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,Int.mul_assoc] at h ⊢
  rw [Int.mul_comm x l] at h;omega
def line (a n s : Int) := (2*a+1)*s-n*(a*(a+1))
theorem tangent (l : List W) (a : Int) :
    line a l.length (S l (bc p.u p.C)) ≤ sq p.u p.C l := by
  have h := mono l (fun w => (2*a+1)*bc p.u p.C w-a*(a+1))
    (fun w => bc p.u p.C w*bc p.u p.C w) (fun w _ => step _ _)
  rw [sub,scale,constant] at h;exact h
theorem census (a b c e : Int) :
    p.energy+p.mass + line b 392 (8*p.m)+line c 448 (8*p.m)+line e 49 p.m+
    line a (2352-p.m) (40*p.m-p.mass) ≤ p.m*(p.m+56) := by
  have w := p.tangent p.pts b
  have x := p.tangent p.front c
  have y := p.tangent p.parents e
  have z := p.tangent p.rest a
  rw [p.pc,p.sizes.1] at w;rw [p.fc,p.sizes.2.1] at x
  rw [p.rc,p.sizes.2.2.1] at y
  rw [p.sizes.2.2.2,show (p.rest.length:Int)=2352-p.m by unfold m;have := p.zc;omega] at z
  have := p.gram
  rw [show ((392:Nat):Int)=392 by decide] at w
  rw [show ((448:Nat):Int)=448 by decide] at x
  rw [show ((49:Nat):Int)=49 by decide] at y
  omega
theorem localCost (t d : Int) (b : 17≤t ∧ t≤d ∧ d≤40) :
    t*(t+d-57)+680 ≤ d*d ∧
    9*(t*(t+d-57))-812 ≤ 19*(d*d)-570*d ∧
    5*(t*(t+d-57))-7308 ≤ 19*(d*d)-798*d := by
  have u := Int.mul_nonneg (show 0≤t-17 by omega) (show 0≤d-t by omega)
  have v := Int.mul_nonneg (show 0≤d-17 by omega) (show 0≤40-d by omega)
  have w := step d 28
  have w0 := step d 17
  have h := step d 19
  have l := step d 18
  have e := step d 23
  by_cases c : 20≤d
  · have x := Int.mul_nonneg (show 0≤d-t by omega) (show 0≤t+2*d-57 by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm t 2] at x u v ⊢
    simp only [Int.mul_comm d t,Int.mul_left_comm d 2] at x u
    omega
  · have y := Int.mul_nonneg (show 0≤t-17 by omega) (show 0≤40-d-t by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add] at y u v ⊢
    omega
theorem prices :
    680*p.m ≤ p.energy ∧ -812*p.m ≤ 19*p.energy-570*p.mass ∧
    -7308*p.m ≤ 19*p.energy-798*p.mass := by
  let f := fun i => p.t i*(p.t i+p.d i-57)
  let g := fun i => p.d i*p.d i
  have a := mono p.u.ls (fun i => f i+680) g (fun i _ => (localCost _ _ (p.bounds i)).1)
  have b := mono p.u.ls (fun i => 9*f i-812) (fun i => 19*g i-570*p.d i)
    (fun i _ => (localCost _ _ (p.bounds i)).2.1)
  have c := mono p.u.ls (fun i => 5*f i-7308) (fun i => 19*g i-798*p.d i)
    (fun i _ => (localCost _ _ (p.bounds i)).2.2)
  simp only [add,sub,scale,constant] at a b c
  have q : 0 ≤ S p.u.ls f := p.surplus
  unfold energy m mass;unfold g at a b c;omega
theorem chord (l x r : Int) (a : l≤x) (b : x≤r) : x*x≤(l+r)*x-l*r := by
  have h := Int.mul_nonneg (show 0≤x-l by omega) (show 0≤r-x by omega)
  simp only [Int.mul_sub,Int.sub_mul] at h;rw [Int.mul_comm x r] at h
  rw [Int.add_mul];omega
theorem support : 1535 ≤ p.m := by
  have h := p.prices
  have pos : 1≤p.m := by unfold m;have := p.nonempty;omega
  have r : 681 ≤ p.m := by
    have e := p.census 0 0 0 0
    simp only [line,Int.mul_zero,Int.zero_add,Int.one_mul,Int.mul_add] at e
    by_cases b : p.m ≤ 680
    · have w := chord 1 p.m 680 pos b;omega
    · omega
  apply Classical.byContradiction;intro no
  by_cases b : p.m≤1300
  · have z := p.census 15 18 16 18
    have := chord 681 p.m 1300 r b
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z
    omega
  · have z := p.census 21 31 27 31
    have := chord 1301 p.m 1534 (by omega) (by omega)
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z
    omega
#print axioms support
def pay (c d : Int) := 100*c*(40-d)/(57-d)
def Good (a k b c d : Int) : Prop :=
  let w := pay c d
  w ≤ 100*c ∧ (57-d)*w ≤ 100*c*(40-d) ∧
  100*(k*17+d*d-2*a*d-b)+17*w ≥ 0 ∧
  100*(k*d+d*d-2*a*d-b-c*(d-17))+d*w ≥ 0
instance (a k b c d : Int) : Decidable (Good a k b c d) := by unfold Good; infer_instance
def Valid (a k b c : Int) := ∀ d ∈ (List.range 24), Good a k b c (17+d)
theorem table :
    Valid 25 9 (-365) 14 ∧ Valid 25 32 141 32 ∧ Valid 34 12 (-916) 12 := by
  unfold Valid
  decide
theorem good {a k b c : Int} (v : Valid a k b c) (i : V) : Good a k b c (p.d i) := by
  have := p.bounds i
  have z := v (p.d i-17).toNat (List.mem_range.mpr (by omega))
  rwa [show 17+((p.d i-17).toNat:Int)=p.d i by omega] at z
theorem charge {a k b c : Int} (v : Valid a k b c) (i j : V) (e : p.loss i j=1) :
    p.t i*pay c (p.d j) ≤ 100*c*(p.t i-17) := by
  obtain ⟨aa,y,_⟩ := p.good v j
  have := p.price i j e
  have z := Int.mul_le_mul_of_nonneg_left aa (show 0≤p.t i-(57-p.d j) by omega)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (p.t i) (100*c),
    Int.mul_comm (p.d j) (100*c),Int.mul_comm 57 (100*c)] at y z ⊢
  omega
theorem rowPay {a k b c : Int} (v : Valid a k b c) (i : V) :
    S p.u.ls (fun j => p.loss i j*pay c (p.d j)) ≤ 100*c*(p.t i-17) := by
  have z := mono p.u.ls (fun j => p.t i*(p.loss i j*pay c (p.d j)))
    (fun j => p.loss i j*(100*c*(p.t i-17))) (by
      intro j _
      rcases p.lb i j with e|e
      · simp [e]
      · simpa only [e,Int.one_mul] using p.charge v i j e)
  rw [scale,right] at z
  have := p.bounds i
  exact Int.le_of_mul_le_mul_left z (by omega)
theorem globalPay {a k b c : Int} (v : Valid a k b c) :
    S p.u.ls (fun i => p.t i*pay c (p.d i)) ≤ 100*c*(S p.u.ls p.t-17*p.m) := by
  have z := mono p.u.ls _ _ (fun i _ => p.rowPay v i)
  rw [swap,scale,sub,constant] at z
  have s : ∀ i j, p.loss i j=p.loss j i := by intro i j;unfold loss;rw [p.sa i j,p.sb i j]
  have r : ∀ j, S p.u.ls (fun i => p.loss i j)=p.t j := by
    intro j;unfold t;congr 1;funext i;exact s i j
  simp only [right,r] at z
  unfold m;rw [Int.mul_comm 17];exact z
theorem priceLine {a k b c : Int} (v : Valid a k b c) (i : V) :
    100*c*(p.t i-17) - p.t i*pay c (p.d i) ≤
    100*(k*p.t i+p.d i*p.d i-2*a*p.d i-b) := by
  obtain ⟨_,_,a,z⟩ := p.good v i
  have h := p.bounds i
  by_cases l : 0 ≤ 100*k-100*c+pay c (p.d i)
  · have g := Int.mul_nonneg (show 0≤p.t i-17 by omega) l
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc,Int.mul_left_comm (p.t i) 100,
      Int.mul_comm (p.t i) k,Int.mul_comm (p.t i) c,Int.mul_comm 17 k,Int.mul_comm 17 c] at g a ⊢
    omega
  · have g := Int.mul_nonneg (show 0≤p.d i-p.t i by omega)
      (show 0≤100*c-100*k-pay c (p.d i) by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc,Int.mul_left_comm (p.t i) 100,
      Int.mul_left_comm (p.d i) 100,Int.mul_comm (p.d i) k,Int.mul_comm (p.d i) c,
      Int.mul_comm (p.t i) k,Int.mul_comm (p.t i) c] at g z ⊢
    omega
theorem weighted {a k b c : Int} (v : Valid a k b c) :
    b*p.m ≤ k*S p.u.ls p.t+p.energy-2*a*p.mass := by
  have z := mono p.u.ls _ _ (fun i _ => p.priceLine v i)
  simp only [sub,scale,add,constant] at z
  have w := p.globalPay v
  rw [Int.mul_comm _ b,Int.mul_comm _ (17:Int)] at z
  unfold m at w;unfold m mass energy;omega
theorem cover (i j : V) (e : p.loss i j=1) : 57-p.d j ≤ S p.u.ls (fun k => p.gain i k*S p.out (fun w => p.C j w*p.C k w)) ∧
    ∀ k, p.gain i k*S p.out (fun w => p.C j w*p.C k w) ≤ p.gain i k := by
  have r := mono p.out (fun w => p.C j w*p.C j w)
    (fun w => p.C j w*S p.u.ls (fun k => p.gain i k*p.C k w)) (by
      intro w _;exact Int.mul_le_mul_of_nonneg_left (by
        have b := p.bal i (fun k => p.C k w) (p.mixed i w)
        have l := term p.u.ls (fun k => p.loss i k*p.C k w) (by
          intro k _;rcases p.lb i k with a|a <;> rcases p.cb k w with c|c <;> simp [a,c]) j (p.u.all j)
        rw [b] at l;simpa [e] using l) (by have := p.cb j w;omega))
  have same : (fun w => p.C j w*p.C j w)=p.C j := by
    funext w;rcases p.cb j w with a|a <;> simp [a]
  have comm : ∀ w k, p.C j w*(p.gain i k*p.C k w)=p.gain i k*(p.C j w*p.C k w) :=
    fun _ _ => Int.mul_left_comm _ _ _
  rw [same,p.ext] at r
  simp only [← scale,comm] at r
  rw [swap] at r;simp only [scale] at r
  refine ⟨r,?_⟩
  intro k

  rcases p.gb i k with a|a
  · simp [a]
  have d : j≠k := by
    intro q;subst k;unfold gain at a;unfold loss at e
    rcases p.ab i j with b|b <;> simp [b] at a e
  simpa only [a,Int.one_mul] using p.simple j k d
def Second := ∀ i j, S p.u.ls (fun k => p.B i k*p.B j k)+p.B i j+
    S p.out (fun w => p.C i w*p.C j w)=56*eqI i j+1
theorem clean (h : p.Second) (i j : V) (a : p.B i j=1) (n : i≠j) :
    S p.out (fun w => p.C i w*p.C j w) ≤ 0 := by
  have z := h i j;rw [show eqI i j=0 from if_neg n] at z
  have := nn p.u.ls (fun k => p.B i k*p.B j k) (by
    intro k _;rcases p.bb i k with u|u <;> rcases p.bb j k with b|b <;> simp [u,b])
  omega
theorem kept (h : p.Second) (i j k : V) (e : p.loss i j=1)
    (a : p.t i=17) (x : p.B i k=1) (y : p.B j k=1) : p.A i k=1 := by
  obtain ⟨lo,up⟩ := p.cover i j e
  have := p.limit j
  have z := extSum p.u _ _ up (by
    have l := mono p.u.ls _ _ (fun k _ => up k)
    rw [p.gainSum] at l ⊢;omega)
  have w := congrFun z k
  have n : j≠k := by intro r;subst k;unfold loss at e;simp [x] at e
  have := p.clean h j k y n
  rcases p.ab i k with f|f
  · simp [gain,x,f] at w;omega
  · exact f
theorem strict (h : p.Second) (i j : V) (e : p.loss i j=1) :
    p.t i≠17 ∨ p.t j≠17 := by
  by_cases a : p.t i=17
  · right;intro b
    have z := h i j
    have l := p.path i j
    have f : p.A i j=1 ∧ p.B i j=0 := by
      unfold loss at e
      rcases p.ab i j with u|u <;> rcases p.bb i j with v|v <;> simp [u,v] at e ⊢
    have le := mono p.u.ls (fun k => p.B i k*p.B j k) (fun k => p.A i k*p.A j k) (by
      intro k _
      have r : p.loss j i=1 := by unfold loss;rw [p.sa j i,p.sb j i];exact e
      by_cases s : p.B i k=1 ∧ p.B j k=1
      · dsimp only;rw [p.kept h i j k e a s.1 s.2,p.kept h j i k r b s.2 s.1,s.1,s.2];decide
      rcases p.ab i k with u|u <;> rcases p.ab j k with v|v <;>
        rcases p.bb i k with x|x <;> rcases p.bb j k with y|y <;> simp [u,v,x,y] at s ⊢)
    unfold out at z;omega
  · exact Or.inl a
def sign (i : V) : Int := if p.t i=17 then 1 else -1
theorem packing (h : p.Second) : 612*p.m ≤ 35*S p.u.ls p.t := by
  have z := mono p.u.ls (fun i => S p.u.ls (fun j => p.loss i j*p.sign i+p.loss j i*p.sign j))
    (fun _ => 0) (by
      intro i _
      rw [← show S p.u.ls (fun _ => 0)=0 by rw [constant];simp]
      apply mono;intro j _
      have r : p.loss j i=p.loss i j := by unfold loss;rw [p.sa j i,p.sb j i]
      rw [r];rcases p.lb i j with e|e
      · simp [e]
      · have := p.strict h i j e
        unfold sign;rw [e];split <;> split <;> omega)
  simp only [add,right,constant] at z
  rw [swap p.u.ls p.u.ls (fun i j => p.loss j i*p.sign j)] at z
  simp only [right] at z
  have q := mono p.u.ls (fun _ => 612) (fun i => 35*p.t i+p.t i*p.sign i) (by
    intro i _;have := p.bounds i;dsimp only;unfold sign;split <;> omega)
  rw [constant,add,scale] at q;unfold m;unfold t at q ⊢;omega
theorem distance (h : p.Second) : 40200 ≤ S p.u.ls p.t := by
  have s := p.support
  by_cases l : p.m≤1814
  · have z := p.census 25 33 29 33
    have := p.weighted table.1
    have := chord 1535 p.m 1814 s l
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z;omega
  by_cases g : p.m≤2193
  · have z := p.census 25 38 33 38
    have := p.weighted table.2.1
    have := chord 1815 p.m 2193 (by omega) g
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z;omega
  by_cases w : p.m≤2338
  · have z := p.census 34 47 41 47
    have := p.weighted table.2.2
    have := chord 2194 p.m 2338 (by omega) w
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z;omega
  · have := p.packing h;omega
end Pair
end Comparison
namespace Lists
variable {I J : Type}
structure Code (I J : Type) where
  labels : Universe I
  slots : Universe J
  size : slots.ls.length=94080
  choices : J → List Int
  simple : ∀ j, (choices j).Nodup
  digit : I → J → Int
  legal : ∀ i j, digit i j ∈ choices j
  link : ∀ i k, i≠k → ∃ (X Y : Type) (p : Comparison.Pair X Y), p.Second ∧
    S p.u.ls p.t ≤ S slots.ls (fun j => 1-eqI (digit i j) (digit k j))
namespace Code
variable (c : Code I J)
def n := (c.labels.ls.length:Int)
def count (j : J) (x : Int) := S c.labels.ls (fun i => eqI (c.digit i j) x)
def r (j : J) := ((c.choices j).length:Int)
def dist (i k : I) := S c.slots.ls (fun j => 1-eqI (c.digit i j) (c.digit k j))
def total := S c.labels.ls (fun i => S c.labels.ls (c.dist i))
def collision (j : J) := S (c.choices j) (fun x => c.count j x*c.count j x)
def capacity (j : J) := c.n*c.n-c.collision j
theorem lower : 40200*(c.n*(c.n-1)) ≤ c.total := by
  have z := mono c.labels.ls (fun i => S c.labels.ls (fun k => 40200*(1-eqI i k)))
    (fun i => S c.labels.ls (c.dist i)) (by
      intro i _;apply mono;intro k _
      by_cases e : i=k
      · subst k;simp [eqI,dist,constant]
      · obtain ⟨X,Y,p,h,b⟩ := c.link i k e
        have := p.distance h
        change _ ≤ c.dist i k at b
        rw [show eqI i k=0 from if_neg e];omega)
  simp only [scale,sub,constant,deltaOne,Int.mul_one] at z
  unfold n total;rw [Int.mul_sub,Int.mul_one];exact z
theorem freq (j : J) : S (c.choices j) (c.count j)=c.n := by
  unfold count;rw [swap]
  have u : ∀ i, S (c.choices j) (eqI (c.digit i j))=1 := by
    intro i
    simpa [c.legal i j] using deltaAux (c.choices j) (c.simple j) (c.digit i j) (fun _ => 1)
  simp only [u,constant,n,Int.mul_one]
theorem hits (j : J) :
    S c.labels.ls (fun i => S c.labels.ls (fun k => eqI (c.digit i j) (c.digit k j))) =
      c.collision j := by
  have a : ∀ i, S c.labels.ls (fun k => eqI (c.digit i j) (c.digit k j))=
      S (c.choices j) (fun x => eqI (c.digit i j) x*c.count j x) := by
    intro i;rw [deltaAux _ (c.simple j),if_pos (c.legal i j)]
    unfold count;congr 1;funext k;by_cases l : c.digit i j=c.digit k j
    · simp [eqI,l]
    · simp [eqI,l,Ne.symm l]
  simp only [a];rw [swap];simp only [right,count,collision]
theorem doubleCount : c.total=S c.slots.ls c.capacity := by
  unfold total dist
  have a : ∀ i, S c.labels.ls (fun k => S c.slots.ls (fun j =>
      1-eqI (c.digit i j) (c.digit k j))) =
      S c.slots.ls (fun j => S c.labels.ls (fun k => 1-eqI (c.digit i j) (c.digit k j))) :=
    fun i => swap _ _ _
  simp only [a];rw [swap];unfold capacity;simp only [sub,constant,c.hits,capacity,n,Int.mul_one]
def cap (n r a : Int) := n*n-(2*a+1)*n+r*(a*(a+1))
theorem slotBound (j : J) (a : Int) : c.capacity j≤cap c.n (c.r j) a := by
  have z := mono (c.choices j) (fun x => (2*a+1)*c.count j x-a*(a+1))
    (fun x => c.count j x*c.count j x) (fun x _ => Comparison.Pair.step _ _)
  rw [sub,scale,c.freq,constant] at z
  unfold capacity collision cap r;omega
theorem listBound (a : J → Int) : 40200*(c.n*(c.n-1)) ≤
    S c.slots.ls (fun j => cap c.n (c.r j) (a j)) := by
  have h := c.lower;rw [c.doubleCount] at h
  exact Int.le_trans h (mono _ _ _ (fun j _ => c.slotBound j (a j)))
theorem smooth (j : J) : c.n*c.n ≤ c.r j*c.collision j := by
  have z := nn (c.choices j) (fun x => S (c.choices j) (fun y =>
    (c.count j x-c.count j y)*(c.count j x-c.count j y))) (by
      intro x _;apply nn;intro y _
      have t := Comparison.Pair.step (c.count j x-c.count j y) 0
      have u := Comparison.Pair.step (c.count j x-c.count j y) (-1)
      omega)
  have id : ∀ x y : Int, (x-y)*(x-y)=x*x+y*y-2*(x*y) := by
    intro x y;simp only [Int.sub_mul,Int.mul_sub];rw [Int.mul_comm y x];omega
  simp only [id,sub,add,constant,scale,right,c.freq] at z
  unfold r collision;omega
def extra (j : J) := c.r j-1
def budget := S c.slots.ls c.extra
theorem localBudget (j : J) : 2*c.capacity j ≤ c.extra j*(c.n*c.n) := by
  have z := c.smooth j
  have p : 0≤c.collision j := nn _ _ (by
    intro x _
    have := Comparison.Pair.step (c.count j x) 0
    have := Comparison.Pair.step (c.count j x) (-1)
    omega)
  unfold capacity extra
  by_cases b : c.r j≤2
  · have l : c.r j=0 ∨ c.r j=1 ∨ c.r j=2 := by unfold r at *;omega
    rcases l with a|a|a <;> rw [a] at z ⊢ <;> omega
  · have u := Int.mul_le_mul_of_nonneg_right (show 2≤c.r j-1 by omega)
      (show 0≤c.n*c.n from Int.mul_nonneg (by unfold n;omega) (by unfold n;omega))
    omega
theorem continuous : 80400*(c.n-1)≤c.budget*c.n := by
  have z := mono c.slots.ls (fun j => 2*c.capacity j)
    (fun j => c.extra j*(c.n*c.n)) (fun j _ => c.localBudget j)
  rw [scale,right,← c.doubleCount] at z
  have h := c.lower
  by_cases b : c.n=0
  · rw [b];omega
  apply Int.le_of_mul_le_mul_right _ (show 0<c.n by unfold n at *;omega)
  unfold budget;rw [Int.mul_assoc,Int.mul_assoc,Int.mul_comm (c.n-1)];omega
theorem ceiling (k : Int) (b : c.budget*k<80400*(k-1)) (p : 0<k) : c.n<k := by
  have y : c.budget<80400 := by
    apply Int.lt_of_mul_lt_mul_right _ (by omega : 0≤k)
    rw [Int.mul_sub] at b;omega
  by_cases l : k≤c.n
  · have z := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt y) (show 0≤c.n-k by omega)
    have := c.continuous
    simp only [Int.mul_sub] at b z this;omega
  · omega
theorem cutoffs :
    (c.budget<40200 → c.n≤1) ∧ (c.budget<53600 → c.n≤2) ∧
    (c.budget<60300 → c.n≤3) ∧ (c.budget<72360 → c.n≤9) := by
  exact ⟨fun _ => by have := c.ceiling 2 (by omega) (by decide);omega,
    fun _ => by have := c.ceiling 3 (by omega) (by decide);omega,
    fun _ => by have := c.ceiling 4 (by omega) (by decide);omega,
    fun _ => by have := c.ceiling 10 (by omega) (by decide);omega⟩
theorem integerBudget (a : Int) (p : 0≤a) (l : c.n=2*a ∨ c.n=2*a+1) :
    40200*(c.n*(c.n-1)) ≤ c.budget*(2*a*(c.n-a)) := by
  have h := c.lower;rw [c.doubleCount] at h
  unfold budget;rw [← right]
  apply Int.le_trans h
  apply mono;intro j _
  dsimp only [extra]
  have z := c.slotBound j a
  have u := c.slotBound j 0
  have v := c.slotBound j c.n
  unfold cap at z u v
  have pos : 0≤a*a := Int.mul_nonneg p p
  by_cases y : c.r j≤1
  · have b : c.r j=0 ∨ c.r j=1 := by unfold r at *;omega
    rcases b with e|e <;> rcases l with w|w <;> rw [w,e] at v ⊢ <;>
      simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm a 2,
        Int.one_mul,Int.mul_one] at v ⊢ <;> omega
  by_cases y2 : c.r j=2
  · rcases l with w|w <;> rw [w,y2] at z ⊢ <;>
      simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm a 2,
        Int.one_mul,Int.mul_one] at z ⊢ <;> omega
  have m := Int.mul_le_mul_of_nonneg_right (show 2≤c.r j-1 by omega)
    (Int.mul_nonneg (show 0≤2*a by omega) (show 0≤c.n-a by omega))
  apply Int.le_trans _ m
  rcases l with w|w <;> rw [w] at u ⊢ <;>
    simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm a 2,
      Int.mul_zero,Int.zero_mul,Int.one_mul,Int.mul_one] at u ⊢ <;> omega
theorem oddCuts :
    (c.budget<60300 → c.n≤2) ∧ (c.budget<67000 → c.n≤4) ∧
    (c.budget<72360 → c.n≤8) := by
  constructor
  · intro b
    have := c.cutoffs.2.2.1 b
    by_cases w : c.n=3
    · have q := c.integerBudget 1 (by decide) (by omega);rw [w] at q;omega
    · omega
  constructor
  · intro b
    have := c.ceiling 6 (by omega) (by decide)
    by_cases w : c.n=5
    · have q := c.integerBudget 2 (by decide) (by omega);rw [w] at q;omega
    · omega
  · intro b
    have := c.cutoffs.2.2.2 b
    by_cases w : c.n=9
    · have q := c.integerBudget 4 (by decide) (by omega);rw [w] at q;omega
    · omega
#print axioms doubleCount
#print axioms listBound
#print axioms continuous
#print axioms integerBudget
#print axioms oddCuts
end Code
end Lists
end
end Residue

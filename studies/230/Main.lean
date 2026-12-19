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
namespace Comparison.Pair
variable (p : Pair V W)
theorem tariffs : Valid 25 7 (-414) 12 ∧ Valid 28 13 (-466) 15 ∧
    Valid 28 25 (-215) 25 ∧ Valid 31 18 (-574) 18 := by
  unfold Valid;decide
theorem improved (h : p.Second) : 40500 ≤ S p.u.ls p.t := by
  have s := p.support
  by_cases l : p.m≤1794
  · have z := p.census 25 34 30 34
    have := p.weighted tariffs.1
    have := chord 1535 p.m 1794 s l
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z;omega
  by_cases g : p.m≤2041
  · have z := p.census 28 39 34 39
    have := p.weighted tariffs.2.1
    have := chord 1795 p.m 2041 (by omega) g
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z;omega
  by_cases w : p.m≤2312
  · have z := p.census 28 47 41 47
    have := p.weighted tariffs.2.2.1
    have := chord 2042 p.m 2312 (by omega) w
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z;omega
  by_cases r : p.m≤2317
  · have z := p.census 31 47 41 47
    have := p.weighted tariffs.2.2.2
    have := chord 2313 p.m 2317 (by omega) r
    simp only [line,Int.mul_add,Int.sub_mul,Int.mul_sub] at z;omega
  · have := p.packing h;omega
#print axioms improved
end Comparison.Pair
structure Frame (V W : Type) where
  v : Universe V
  w : Universe W
  size : v.ls.length=2352
  U : V → W → Int
  T : V → W → Int
  ub : ∀ i x, U i x=0 ∨ U i x=1
  tb : ∀ i x, T i x=0 ∨ T i x=1
  width : ∀ i, S w.ls (U i)=17
  target : ∀ i, S w.ls (T i)=680
  load : ∀ i, S w.ls (fun x => U i x*S v.ls (fun j => U j x))=768
namespace Frame
variable (f : Frame V W)
def H (i j : V) := S f.w.ls (fun x => f.U i x*f.U j x)
def eligible (i j : V) := ∀ x, f.U j x=1 → f.T i x=1
theorem rowH (i : V) : S f.v.ls (f.H i)=768 := by
  unfold H;rw [swap];simp only [scale];exact f.load i
theorem shared (j k : V) (x : W) (a : f.U j x=1) (b : f.U k x=1) :
    1≤f.H j k := by
  have h := term f.w.ls (fun y => f.U j y*f.U k y) (by
    intro y _;rcases f.ub j y with u|u <;> rcases f.ub k y with v|v <;> simp [u,v]) x (f.w.all x)
  simpa [H,a,b] using h
structure Graph (V : Type) where
  A : V → V → Int
  bitA : ∀ i j, A i j=0 ∨ A i j=1
  sym : ∀ i j, A i j=A j i
  diag : ∀ i, A i i=0
variable (g : Graph V)
def d (i : V) := S f.v.ls (g.A i)
def mass := S f.v.ls (f.d g)
def D := 94080-f.mass g
def variance := S f.v.ls (fun i => (40-f.d g i)*(40-f.d g i))
def slack (i j : V) := 56*eqI i j+1-f.H i j-g.A i j-
  S f.v.ls (fun k => g.A i k*g.A j k)
def mixed (i : V) (x : W) := S f.v.ls (fun j => g.A i j*f.U j x)
def Pack := (∀ i j, 0≤f.slack g i j) ∧ (∀ i j, g.A i j=1 → f.eligible i j)
def Full := (∀ i j, f.slack g i j=0) ∧ (∀ i x, f.mixed g i x=f.T i x) ∧
  ∀ i, f.d g i=40
theorem col (i : V) : S f.v.ls (fun j => g.A j i)=f.d g i := by
  unfold d;congr 1;funext j;exact g.sym _ _
theorem rowSlack (i : V) :
    S f.v.ls (f.slack g i)=1640-f.d g i-S f.v.ls (fun k => g.A i k*f.d g k) := by
  unfold slack
  rw [sub,sub,sub,add,scale,deltaOne,constant,f.rowH,swap]
  simp only [scale,f.col,f.size,d];omega
theorem total :
    S f.v.ls (fun i => S f.v.ls (f.slack g i))+f.variance g=81*f.D g := by
  have id : ∀ i, (40-f.d g i)*(40-f.d g i)=1600-80*f.d g i+f.d g i*f.d g i := by
    intro i;simp only [Int.sub_mul,Int.mul_sub];omega
  simp only [f.rowSlack,sub,constant,variance,id,add,scale]
  rw [swap f.v.ls f.v.ls (fun i k => g.A i k*f.d g k)]
  simp only [right,f.col,f.size,D,mass];omega
theorem posSq {x : Int} (b : x≠0) : 0<x*x := by
  by_cases l : 0<x
  · exact Int.mul_pos l l
  have z := Int.mul_pos (show 0< -x by omega) (show 0< -x by omega)
  simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using z
theorem square (x : Int) : 0≤x*x := by
  by_cases b : x=0
  · simp [b]
  have := posSq b;omega
theorem nonneg : 0≤f.variance g :=
  nn _ _ (fun _ _ => square _)
theorem bound (p : ∀ i j, 0≤f.slack g i j) : f.mass g≤94080 := by
  have z := nn f.v.ls (fun i => S f.v.ls (f.slack g i))
    (fun i _ => nn _ _ (fun j _ => p i j))
  have := f.nonneg g;have h := f.total g;unfold D at h;omega
theorem rigid (p : ∀ i j, 0≤f.slack g i j) (m : 94080≤f.mass g) :
    (∀ i j, f.slack g i j=0) ∧ ∀ i, f.d g i=40 := by
  have a := nn f.v.ls (fun i => S f.v.ls (f.slack g i))
    (fun i _ => nn _ _ (fun j _ => p i j))
  have := f.nonneg g;have h := f.total g;unfold D at h
  constructor
  · intro i j
    have t := term f.v.ls (fun i => S f.v.ls (f.slack g i))
      (fun i _ => nn _ _ (fun j _ => p i j)) i (f.v.all i)
    have := term f.v.ls (f.slack g i) (fun k _ => p i k) j (f.v.all j)
    dsimp only at t;have := p i j;omega
  · intro i
    have t := term f.v.ls (fun i => (40-f.d g i)*(40-f.d g i))
      (fun _ _ => square _) i (f.v.all i)
    dsimp only at t;change _ ≤ f.variance g at t
    by_cases b : 40-f.d g i=0
    · omega
    · have := posSq b;omega
theorem atMost (p : f.Pack g) (i : V) (x : W) : f.mixed g i x ≤ f.T i x := by
  let z := fun j => g.A i j*f.U j x
  have b : ∀ j, z j=0 ∨ z j=1 := by
    intro j;unfold z;rcases g.bitA i j with a|a <;> rcases f.ub j x with c|c <;> simp [a,c]
  have one : ∀ j, z j=1 → g.A i j=1 ∧ f.U j x=1 := by
    intro j;unfold z;rcases g.bitA i j with a|a <;> rcases f.ub j x with c|c <;> simp [a,c]
  change S f.v.ls z ≤ _
  by_cases e : 0<S f.v.ls z
  · obtain ⟨j,h⟩ := pick f.v z b e
    rw [p.2 i j (one j h).1 x (one j h).2]
    apply Int.le_of_not_gt;intro q
    obtain ⟨u,v,n,r,s⟩ := two f.v z b q
    have sh := f.shared u v x (one u r).2 (one v s).2
    have a := term f.v.ls (fun k => g.A u k*g.A v k) (by
      intro k _;rcases g.bitA u k with l|l <;> rcases g.bitA v k with y|y <;> simp [l,y]) i (f.v.all i)
    dsimp only at a;rw [g.sym u i,g.sym v i,(one u r).1,(one v s).1] at a
    have c := p.1 u v;unfold slack at c;rw [show eqI u v=0 from if_neg n] at c
    have := g.bitA u v;omega
  · have := f.tb i x;omega
theorem mixedMass (i : V) : S f.w.ls (f.mixed g i)=17*f.d g i := by
  unfold mixed;rw [swap];simp only [scale,f.width,right,d,Int.mul_comm 17]
theorem eligibleOf (a : ∀ i x, f.mixed g i x=f.T i x) (i j : V)
    (e : g.A i j=1) : f.eligible i j := by
  intro x h
  have t := term f.v.ls (fun k => g.A i k*f.U k x) (by
    intro k _;rcases g.bitA i k with l|l <;> rcases f.ub k x with y|y <;> simp [l,y]) j (f.v.all j)
  dsimp only at t;rw [e,h] at t;have := f.tb i x;have u := a i x;unfold mixed at u;omega
theorem criterion : f.Full g ↔ f.Pack g ∧ 94080≤f.mass g := by
  constructor
  · rintro ⟨s,a,b⟩
    refine ⟨⟨fun i j => by rw [s];omega,f.eligibleOf g a⟩,?_⟩
    unfold mass;rw [show f.d g=fun _ => 40 from funext b,constant,f.size];decide
  · rintro ⟨p,m⟩
    obtain ⟨s,dg⟩ := f.rigid g p.1 m
    refine ⟨s,fun i => ?_,dg⟩
    have z := extSum f.w (f.mixed g i) (f.T i) (f.atMost g p i)
      (by rw [f.mixedMass,dg,f.target];decide)
    exact fun x => congrFun z x
def deficit (i : V) := 40-f.d g i
def miss (i : V) (x : W) := f.T i x-f.mixed g i x
theorem missing (i : V) : S f.w.ls (f.miss g i)=17*f.deficit g i := by
  unfold miss deficit;rw [sub,f.target,f.mixedMass];omega
theorem cap (p : f.Pack g) (i : V) : 0≤f.deficit g i := by
  have a := nn f.w.ls (f.miss g i) (fun x _ => Int.sub_nonneg_of_le (f.atMost g p i x))
  rw [f.missing] at a;omega
theorem localSlack (i : V) : S f.v.ls (f.slack g i) =
    41*f.deficit g i+S f.v.ls (fun j => g.A i j*f.deficit g j) := by
  rw [f.rowSlack];simp only [deficit,Int.mul_sub,sub,right,d];omega
theorem hereditary (h : Graph V) (p : f.Pack g) (l : ∀ i j, h.A i j≤g.A i j) :
    f.Pack h := by
  constructor
  · intro i j
    have a := mono f.v.ls (fun k => h.A i k*h.A j k) (fun k => g.A i k*g.A j k)
      (fun k _ => Int.le_trans
        (Int.mul_le_mul_of_nonneg_right (l i k) (by have := h.bitA j k;omega))
        (Int.mul_le_mul_of_nonneg_left (l j k) (by have := g.bitA i k;omega)))
    have b := p.1 i j;have := l i j;unfold slack at b ⊢;omega
  · intro i j e;exact p.2 i j (by have := l i j;have := g.bitA i j;omega)
theorem extendTest (h : Graph V) (l : ∀ i j, g.A i j≤h.A i j) :
    f.Full h ↔ f.Pack g ∧ f.Pack h ∧ f.D h=0 := by
  rw [f.criterion];unfold D
  constructor
  · rintro ⟨p,m⟩;have := f.bound h p.1
    exact ⟨f.hereditary h g p l,p,by omega⟩
  · rintro ⟨_,p,m⟩;exact ⟨p,by omega⟩
theorem diagH (j : V) : f.H j j=17 := by
  have s : (fun x => f.U j x*f.U j x)=f.U j := by
    funext x;rcases f.ub j x with e|e <;> simp [e]
  unfold H;rw [s,f.width]
def thin := ∀ j k, j≠k → f.H j k≤1
theorem thinOf (p : f.Pack g) : f.thin := by
  intro j k n
  have z := p.1 j k;unfold slack at z;rw [show eqI j k=0 from if_neg n] at z
  have := nn f.v.ls (fun i => g.A j i*g.A k i) (by
    intro i _;rcases g.bitA j i with a|a <;> rcases g.bitA k i with b|b <;> simp [a,b])
  have := g.bitA j k;omega
def score (i j : V) := S f.w.ls (fun x => f.U j x*f.miss g i x)
def Ext (h : Graph V) := f.Full h ∧ ∀ i j, g.A i j ≤ h.A i j
variable {g} {h : Graph V}
def inc (g h : Graph V) (i j : V) := h.A i j-g.A i j
theorem incBit (e : f.Ext g h) (i j : V) : inc g h i j=0 ∨ inc g h i j=1 := by
  have := e.2 i j;have := h.bitA i j;have := g.bitA i j;unfold inc;omega
theorem incMass (e : f.Ext g h) (i : V) :
    S f.v.ls (inc g h i)=f.deficit g i := by
  unfold inc deficit;rw [sub];change f.d h i - f.d g i = _
  rw [e.1.2.2]
theorem expand (e : f.Ext g h) (i : V) (x : W) :
    f.miss g i x=S f.v.ls (fun k => inc g h i k*f.U k x) := by
  unfold miss;rw [← e.1.2.1 i x]
  simp only [mixed,inc,Int.sub_mul,sub]
theorem contraction (e : f.Ext g h) (i j : V) :
    f.score g i j=S f.v.ls (fun k => inc g h i k*f.H j k) := by
  unfold score
  simp only [f.expand e,← scale]
  rw [swap]
  have s : ∀ k x, f.U j x*(inc g h i k*f.U k x)=inc g h i k*(f.U j x*f.U k x) :=
    fun _ _ => Int.mul_left_comm _ _ _
  simp only [s,scale,H]
theorem partialPack (e : f.Ext g h) : f.Pack g :=
  f.hereditary h g ((f.criterion h).mp e.1).1 e.2
theorem upper (e : f.Ext g h) (i j : V) : f.score g i j≤17 := by
  have p := f.partialPack e
  have q := mono f.w.ls (fun x => f.U j x*f.miss g i x) (f.U j) (by
    intro x _
    have z := nn f.v.ls (fun k => g.A i k*f.U k x) (by
      intro k _;rcases g.bitA i k with a|a <;> rcases f.ub k x with b|b <;> simp [a,b])
    have := f.tb i x
    dsimp only [miss,mixed];rcases f.ub j x with a|a <;> rw [a] <;> omega)
  rw [f.width] at q;exact q
theorem hit (e : f.Ext g h) (i j : V) (a : inc g h i j=1) : f.score g i j=17 := by
  have z := term f.v.ls (fun k => inc g h i k*f.H j k) (by
    intro k _
    have u : 0≤f.H j k := nn _ _ (by
      intro x _;rcases f.ub j x with s|s <;> rcases f.ub k x with b|b <;> simp [s,b])
    dsimp only;rcases f.incBit e i k with l|l <;> rw [l] <;> omega) j (f.v.all j)
  dsimp only at z;rw [a,f.diagH,← f.contraction e] at z
  have := f.upper e i j;omega
theorem missBound (e : f.Ext g h) (i j : V) (a : inc g h i j=0) :
    f.score g i j≤f.deficit g i := by
  rw [f.contraction e,← f.incMass e]
  apply mono;intro k _
  by_cases n : j=k
  · subst k;simp [a]
  have := f.thinOf g (f.partialPack e) j k n
  rcases f.incBit e i k with l|l <;> simp [l,this]
def forced (g : Graph V) (i j : V) := f.deficit g i<17 ∧ f.score g i j=17
theorem readout (e : f.Ext g h) (i j : V) (l : f.deficit g i<17) :
    inc g h i j=1 ↔ f.forced g i j := by
  constructor
  · exact fun a => ⟨l,f.hit e i j a⟩
  · rintro ⟨_,q⟩
    rcases f.incBit e i j with a|a
    · have := f.missBound e i j a;omega
    · exact a
def option (g : Graph V) (i j : V) :=
  f.score g i j=17 ∧ f.score g j i=17 ∧ g.A i j=0 ∧ i≠j
def closed (g : Graph V) := ∀ i j, f.option g i j → f.deficit g i<17 ∨ f.deficit g j<17
theorem available (e : f.Ext g h) (i j : V) (a : inc g h i j=1) : f.option g i j := by
  have b : inc g h j i=1 := by unfold inc;rw [g.sym j i,h.sym j i];exact a
  refine ⟨f.hit e i j a,f.hit e j i b,?_,?_⟩
  · unfold inc at a;have := h.bitA i j;have := g.bitA i j;omega
  · intro n;subst j;unfold inc at a;rw [g.diag,h.diag] at a;omega
def prediction (g : Graph V) (i j : V) :=
  g.A i j=1 ∨ f.forced g i j ∨ f.forced g j i
theorem decode (e : f.Ext g h) (c : f.closed g) (i j : V) :
    h.A i j=1 ↔ f.prediction g i j := by
  constructor
  · intro r;by_cases a : g.A i j=1
    · exact Or.inl a
    have z : inc g h i j=1 := by unfold inc;have := g.bitA i j;omega
    have w := f.available e i j z
    rcases c i j w with u|u
    · exact Or.inr (Or.inl ⟨u,w.1⟩)
    · exact Or.inr (Or.inr ⟨u,w.2.1⟩)
  · rintro (a|a|a)
    · have := e.2 i j;have := h.bitA i j;omega
    · have z := (f.readout e i j a.1).mpr a;unfold inc at z;have := h.bitA i j;have := g.bitA i j;omega
    · have z := (f.readout e j i a.1).mpr a;unfold inc at z;rw [g.sym j i,h.sym j i] at z
      have := h.bitA i j;have := g.bitA i j;omega
theorem test (c : f.closed g) (a : ∀ i j, h.A i j=1 ↔ f.prediction g i j) :
    (∃ b, f.Ext g b) ↔ f.Pack h ∧ 94080≤f.mass h := by
  rw [← f.criterion]
  constructor
  · rintro ⟨b,e⟩
    have eq : b.A=h.A := by
      funext i j
      have := (f.decode e c i j).trans (a i j).symm
      have := b.bitA i j;have := h.bitA i j;omega
    have r : b=h := by cases b;cases h;congr
    rw [← r];exact e.1
  · intro p;refine ⟨h,p,fun i j => ?_⟩
    rcases g.bitA i j with z|z
    · have := h.bitA i j;omega
    · rw [(a i j).mpr (Or.inl z),z];omega
theorem unique (c : f.closed g) (e : f.Ext g h) {b : Graph V} (q : f.Ext g b) :
    h.A=b.A := by
  funext i j
  have := (f.decode e c i j).trans (f.decode q c i j).symm
  have := b.bitA i j;have := h.bitA i j;omega
abbrev Mask (V : Type) := V → V → Prop
def toll (s : Mask V) (i j k : V) (v : W → Int) : Int :=
  if s i k ∧ j≠k then (S f.w.ls (fun x => f.U k x*v x)).natAbs else 0
def price (v : W → Int) (j : V) := S f.w.ls (fun x => f.U j x*v x)
def pivot (s : Mask V) (i j : V) :=
  ∃ v, S f.v.ls (fun k => f.toll s i j k v)<f.price v j
def covers (s : Mask V) (a b : Graph V) := ∀ i j, a.A i j≠b.A i j → s i j
variable {a b : Graph V}
theorem evaluate (e : f.Full a) (v : W → Int) (i : V) :
    S f.v.ls (fun k => a.A i k*f.price v k)=S f.w.ls (fun x => f.T i x*v x) := by
  unfold price;simp only [← scale,Int.mul_assoc]
  rw [swap];simp only [← Int.mul_assoc,right]
  have t : ∀ x, S f.v.ls (fun k => a.A i k*f.U k x)=f.T i x := e.2.1 i
  simp only [t]
theorem symmetricBound (s : Mask V) (c : covers s a b) (i j : V)
    (d : a.A i j=1) (r : b.A i j=0) (v : W → Int) :
    f.price v j ≤ S f.v.ls (fun k => f.toll s i j k v)+
      S f.v.ls (fun k => a.A i k*f.price v k)-S f.v.ls (fun k => b.A i k*f.price v k) := by
  have z := mono f.v.ls (fun k => eqI j k*f.price v k)
    (fun k => f.toll s i j k v+a.A i k*f.price v k-b.A i k*f.price v k) (by
      intro k _
      dsimp only
      by_cases l : j=k
      · subst k;simp [eqI,toll,d,r]
      rw [show eqI j k=0 from if_neg l]
      change 0*_ ≤ (if s i k ∧ j≠k then ((f.price v k).natAbs:Int) else 0)+_-_
      by_cases e : a.A i k=b.A i k
      · rw [e];split <;> omega
      rw [if_pos ⟨c i k e,l⟩]
      have p := @Int.le_natAbs (f.price v k)
      have y := @Int.le_natAbs (-f.price v k)
      rw [Int.natAbs_neg] at y
      rcases a.bitA i k with t|t <;> rcases b.bitA i k with u|u <;> rw [t,u] <;> omega)
  rw [delta,sub,add] at z;exact z
theorem eliminate (h : f.Full a) (q : f.Full b) {s : Mask V} (c : covers s a b)
    (i j : V) (p : f.pivot s i j) : a.A i j=b.A i j := by
  obtain ⟨v,p⟩ := p
  have rev : covers s b a := fun x y d => c x y (Ne.symm d)
  by_cases l : a.A i j=b.A i j
  · exact l
  rcases a.bitA i j with t|t <;> rcases b.bitA i j with u|u
  · omega
  · have z := f.symmetricBound s rev i j u t v
    rw [f.evaluate q,f.evaluate h] at z;omega
  · have z := f.symmetricBound s c i j t u v
    rw [f.evaluate h,f.evaluate q] at z;omega
  · omega
def initial (i j : V) := i≠j ∧ f.eligible i j ∧ f.eligible j i
def refineMask (s : Mask V) (i j : V) :=
  s i j ∧ ¬ f.pivot s i j ∧ ¬ f.pivot s j i
def stage (s : Mask V) : Nat → Mask V
  | 0 => s
  | n+1 => f.refineMask (stage s n)
theorem start (h : f.Full a) (q : f.Full b) : covers f.initial a b := by
  intro i j d
  have l : i≠j := by intro t;subst j;rw [a.diag,b.diag] at d;omega
  by_cases r : a.A i j=1
  · exact ⟨l,f.eligibleOf a h.2.1 i j r,f.eligibleOf a h.2.1 j i (by rw [a.sym];exact r)⟩
  have t : b.A i j=1 := by have := a.bitA i j;have := b.bitA i j;omega
  exact ⟨l,f.eligibleOf b q.2.1 i j t,f.eligibleOf b q.2.1 j i (by rw [b.sym];exact t)⟩
theorem invariant (h : f.Full a) (q : f.Full b) {s : Mask V} (c : covers s a b) (n : Nat) :
    covers (f.stage s n) a b := by
  induction n with
  | zero => exact c
  | succ n ih =>
    intro i j d
    refine ⟨ih i j d,fun p => d (f.eliminate h q ih i j p),fun p => d ?_⟩
    rw [a.sym,b.sym];exact f.eliminate h q ih j i p
theorem complete (h : f.Full a) (q : f.Full b) (n : Nat)
    (empty : ∀ i j, ¬ f.stage f.initial n i j) : a.A=b.A := by
  funext i j;exact Classical.byContradiction (fun d => empty i j (f.invariant h q (f.start h q) n i j d))
def overlap (s : Mask V) (i j k : V) := if s i k ∧ j≠k then f.H k j else 0
theorem hn (i j : V) : 0≤f.H i j := nn _ _ (by
  intro x _;rcases f.ub i x with a|a <;> rcases f.ub j x with b|b <;> simp [a,b])
theorem sparse (s : Mask V) (i j : V) (l : S f.v.ls (f.overlap s i j)<17) :
    f.pivot s i j := by
  refine ⟨f.U j,?_⟩
  have a : (fun k => f.toll s i j k (f.U j))=f.overlap s i j := by
    funext k;unfold toll overlap
    split
    · exact Int.natAbs_of_nonneg (f.hn k j)
    · rfl
  rw [a];change _ < f.H j j;rw [f.diagH];exact l
def others (s : Mask V) (i j k : V) : Int := if s i k ∧ j≠k then 1 else 0
def contrast (j : V) (x : W) := 34*f.U j x-1
theorem contrastValue (j k : V) : f.price (f.contrast j) k=34*f.H k j-17 := by
  simp only [price,contrast,Int.mul_sub,Int.mul_one,Int.mul_left_comm (f.U k _) 34,sub,scale,f.width,H]
theorem small (t : f.thin) (s : Mask V) (i j : V)
    (l : S f.v.ls (others s i j)≤32) : f.pivot s i j := by
  refine ⟨f.contrast j,?_⟩
  have z := mono f.v.ls (fun k => f.toll s i j k (f.contrast j))
    (fun k => 17*others s i j k) (by
      intro k _
      dsimp only [others,toll];split
      · next h =>
          change ((f.price (f.contrast j) k).natAbs:Int)≤17*1
          rw [f.contrastValue]
          have := f.hn k j;have := t k j (Ne.symm h.2)
          rcases (show f.H k j=0 ∨ f.H k j=1 by omega) with e|e <;> rw [e] <;> decide
      · omega)
  rw [scale] at z;rw [f.contrastValue,f.diagH];omega
theorem survivor (h : f.Full a) (q : f.Full b) {s : Mask V} (c : covers s a b)
    (i j : V) (d : a.A i j≠b.A i j) :
    33≤S f.v.ls (others s i j) ∧ 17≤S f.v.ls (f.overlap s i j) := by
  have no : ¬f.pivot s i j := fun p => d (f.eliminate h q c i j p)
  have t := f.thinOf a ((f.criterion a).mp h).1
  exact ⟨by apply Int.le_of_not_gt;intro l;exact no (f.small t s i j (by omega)),
    Int.le_of_not_gt (fun l => no (f.sparse s i j l))⟩
open Comparison
structure Panels (f : Frame V W) where
  points : List W
  front : List W
  parents : List W
  all : f.w.ls=points++front++parents
  pc : points.length=392
  fc : front.length=448
  rc : parents.length=49
  pa : ∀ i, S points (f.U i)=8
  fa : ∀ i, S front (f.U i)=8
  ra : ∀ i, S parents (f.U i)=1
def testRow (a b : Graph V) (i : V) : Bool := decide (a.A i≠b.A i)
abbrev Active (a b : Graph V) := {i // testRow a b i=true}
variable (a b)
def fixedRows := f.v.ls.filter (fun i => !testRow a b i)
def movers : Universe (Active a b) where
  ls := (f.v.ls.filter (testRow a b)).attachWith (fun i => testRow a b i=true)
    (fun _ h => (List.mem_filter.mp h).2)
  all i := by rw [List.mem_attachWith];exact List.mem_filter.mpr ⟨f.v.all _,i.property⟩
  distinct := by
    apply List.Pairwise.of_map (S:=fun i j : V => i≠j) Subtype.val
      (fun _ _ h e => h (congrArg Subtype.val e))
    simp
    exact List.Pairwise.filter _ f.v.distinct
theorem liftS {X Y : Type} (l : List X) (p : X → Y) (z : Y → Int) :
    S (l.map p) z=S l (fun i => z (p i)) := by simp [S,Function.comp_def]
theorem separate (z : V → Int) :
    S (f.movers a b).ls (fun i => z i.val)+S (f.fixedRows a b) z=S f.v.ls z := by
  rw [← liftS _ Subtype.val z]
  unfold movers fixedRows;dsimp only
  have eq : ∀ l : List V, S (l.filter (testRow a b)) z+
      S (l.filter (fun i => !testRow a b i)) z=S l z := by
    intro l;induction l with
    | nil => simp [S]
    | cons i l ih =>
      cases e : testRow a b i <;> simp [e,S] at ih ⊢ <;> omega
  simpa using eq f.v.ls
theorem sizes : (f.fixedRows a b).length+(f.movers a b).ls.length=2352 := by
  have t := f.separate a b (fun _ => 1)
  rw [constant,constant,constant,f.size] at t;omega
theorem fixed (k : V) (m : k ∈ f.fixedRows a b) : a.A k=b.A k := by
  simpa [fixedRows,testRow] using (List.mem_filter.mp m).2
theorem pointwise (i k : V) (m : k ∈ f.fixedRows a b) : a.A i k=b.A i k := by
  rw [a.sym i k,b.sym i k,f.fixed a b k m]
theorem cancelFixed (i : V) (z : V → Int)
    (e : S f.v.ls (fun k => a.A i k*z k)=S f.v.ls (fun k => b.A i k*z k)) :
    S (f.movers a b).ls (fun k => a.A i k.val*z k.val)=
    S (f.movers a b).ls (fun k => b.A i k.val*z k.val) := by
  have c := mono (f.fixedRows a b) (fun k => a.A i k*z k) (fun k => b.A i k*z k)
    (by intro k m;dsimp only;rw [f.pointwise a b i k m];omega)
  have d := mono (f.fixedRows a b) (fun k => b.A i k*z k) (fun k => a.A i k*z k)
    (by intro k m;dsimp only;rw [f.pointwise a b i k m];omega)
  rw [← f.separate a b,← f.separate a b (fun k => b.A i k*z k)] at e;omega
theorem restrictNe (i : Active a b) :
    (fun j : Active a b => a.A i.val j.val)≠(fun j => b.A i.val j.val) := by
  intro e
  have d : a.A i.val≠b.A i.val := by simpa [testRow] using i.property
  apply d;funext j
  cases h : testRow a b j
  · have q : a.A j=b.A j := by simpa [testRow] using h
    rw [a.sym i.val j,b.sym i.val j,q]
  · exact congrFun e ⟨j,h⟩
theorem inhabited (n : a.A≠b.A) : 0<(f.movers a b).ls.length := by
  apply Classical.byContradiction;intro t
  apply n;funext i
  by_cases e : a.A i=b.A i
  · exact e
  · have r := (f.movers a b).all ⟨i,by simpa [testRow] using e⟩
    rw [List.length_eq_zero_iff.mp (by omega : (f.movers a b).ls.length=0)] at r;simp at r
def joined (i : Active a b) : W ⊕ V → Int
  | .inl x => f.U i.val x
  | .inr j => if testRow a b j then 0 else a.A i.val j
variable {a b}
theorem mixedFixed (h : f.Full a) (q : f.Full b) (i j : V)
    (r : a.A j=b.A j) :
    S f.v.ls (fun k => a.A i k*a.A j k)=S f.v.ls (fun k => b.A i k*a.A j k) := by
  have x := h.1 i j;have y := q.1 i j
  unfold slack at x y;rw [a.sym i j,r] at x;rw [b.sym i j] at y;rw [r];omega
theorem fixedJoin (a b : Graph V) (i : Active a b) (k : V) (m : k∈f.fixedRows a b) :
    f.joined a b i (.inr k)=a.A i.val k ∧ f.joined a b i (.inr k)=b.A i.val k := by
  have r : testRow a b k=false := by simpa using (List.mem_filter.mp m).2
  simp [joined,r,f.pointwise a b i.val k m]
theorem congrS {X : Type} (l : List X) (x y : X → Int) (e : ∀ i ∈ l, x i=y i) : S l x=S l y := by
  apply Int.le_antisymm
  · exact mono _ _ _ (fun i m => by have := e i m;omega)
  · exact mono _ _ _ (fun i m => by have := e i m;omega)
theorem activeEq (a b : Graph V) (i j : Active a b) : eqI i j=eqI i.val j.val := by
  by_cases d : i=j
  · subst j;simp [eqI]
  · have n : i.val≠j.val := fun e => d (Subtype.ext e)
    simp [eqI,d,n]
theorem splitPath (p : f.Panels) (h : f.Full g) (i j : Active a b)
    (r : ∀ (u : Active a b) k, k∈f.fixedRows a b → f.joined a b u (.inr k)=g.A u.val k) :
    S (f.movers a b).ls (fun k => g.A i.val k.val*g.A j.val k.val)+g.A i.val j.val+
    S (p.points.map Sum.inl++p.front.map Sum.inl++p.parents.map Sum.inl++
      (f.fixedRows a b).map Sum.inr) (fun x => f.joined a b i x*f.joined a b j x)=56*eqI i j+1 := by
  have z := h.1 i.val j.val;unfold slack H at z
  rw [p.all,← f.separate a b (fun k => g.A i.val k*g.A j.val k)] at z
  have e := congrS (f.fixedRows a b)
    (fun k => f.joined a b i (.inr k)*f.joined a b j (.inr k))
    (fun k => g.A i.val k*g.A j.val k) (fun k m => by dsimp only;rw [r i k m,r j k m])
  rw [activeEq,Pair.app,liftS _ Sum.inr,e]
  simp only [Pair.app,liftS,joined] at z ⊢;omega
def extract (p : f.Panels) (h : f.Full a) (q : f.Full b) (n : a.A≠b.A) :
    Pair (Active a b) (W ⊕ V) where
  u := f.movers a b
  nonempty := f.inhabited a b n
  A i j := a.A i.val j.val
  B i j := b.A i.val j.val
  C := f.joined a b
  pts := p.points.map Sum.inl
  front := p.front.map Sum.inl
  parents := p.parents.map Sum.inl
  rest := (f.fixedRows a b).map Sum.inr
  pc := by rw [List.length_map,p.pc]
  fc := by rw [List.length_map,p.fc]
  rc := by rw [List.length_map,p.rc]
  zc := by rw [List.length_map,f.sizes]
  ab i j := a.bitA _ _
  bb i j := b.bitA _ _
  cb i w := by
    cases w with
    | inl x => exact f.ub _ _
    | inr k => simp only [joined];split
               · exact Or.inl rfl
               · exact a.bitA _ _
  sa i j := a.sym _ _
  sb i j := b.sym _ _
  changed := restrictNe a b
  pa i := by rw [liftS];exact p.pa _
  fa i := by rw [liftS];exact p.fa _
  ra i := by rw [liftS];exact p.ra _
  za i := by
    have e := congrS (f.fixedRows a b) (fun k => f.joined a b i (.inr k))
      (a.A i.val) (fun k m => (f.fixedJoin a b i k m).1)
    rw [liftS,e,Int.add_comm];unfold Comparison.val
    have t := f.separate a b (a.A i.val)
    exact t.trans (h.2.2 _)
  equal i := by
    have e := f.cancelFixed a b i.val (fun _ => 1) (by
      simp only [Int.mul_one];exact (h.2.2 _).trans (q.2.2 _).symm)
    simpa only [Int.mul_one] using e
  mixed i x := by
    cases x with
    | inl w => exact f.cancelFixed a b i.val (fun k => f.U k w) ((h.2.1 _ _).trans (q.2.1 _ _).symm)
    | inr j =>
      cases e : testRow a b j
      · have r : a.A j=b.A j := by simpa [testRow] using e
        simpa [joined,e,show ∀ k, a.A k j=a.A j k from fun k => a.sym k j] using f.cancelFixed a b i.val (a.A j) (f.mixedFixed h q i.val j r)
      · simp [joined,e]
  path i j := f.splitPath p h i j (fun u k m => (f.fixedJoin a b u k m).1)
theorem both (p : f.Panels) (h : f.Full a) (q : f.Full b) (n : a.A≠b.A) :
    (f.extract p h q n).Second :=
  fun i j => f.splitPath p q i j (fun u k m => (f.fixedJoin a b u k m).2)
#print axioms both
def flag (s : Mask V) (i j : V) : Int := if s i j then 1 else 0
def widthOf (s : Mask V) (i : V) := S f.v.ls (flag s i)
def allowance (s : Mask V) (i : V) :=
  min (f.widthOf s i) (min 80 (2*(f.widthOf f.initial i-40)))
def budget (s : Mask V) := S f.v.ls (f.allowance s)
def remove (a b : Graph V) (i j : V) := a.A i j*(1-b.A i j)
def amount (a b : Graph V) (i : V) := S f.v.ls (remove a b i)
theorem zeroCost (a b : Graph V) (i k : V) (e : a.A i k=b.A i k) :
    remove a b i k=0 := by
  unfold remove;rw [e];rcases b.bitA i k with u|u <;> simp [u]
theorem fullLoss (p : f.Panels) (h : f.Full a) (q : f.Full b) (n : a.A≠b.A) :
    40500≤ S f.v.ls (f.amount a b) := by
  have m := (f.extract p h q n).improved (f.both p h q n)
  have r : ∀ i, S (f.movers a b).ls (fun k => remove a b i k.val)=f.amount a b i := by
    intro i
    have l := f.separate a b (remove a b i)
    have e := congrS (f.fixedRows a b) (remove a b i) (fun _ => 0)
      (fun k t => zeroCost a b i k (f.pointwise a b i k t))
    rw [e,constant,Int.mul_zero,Int.add_zero] at l;exact l
  have e := congrS (f.fixedRows a b) (f.amount a b) (fun _ => 0) (by
    intro i t;unfold amount
    have u := congrS f.v.ls (remove a b i) (fun _ => 0)
      (fun k _ => zeroCost a b i k (congrFun (f.fixed a b i t) k))
    rw [u,constant,Int.mul_zero])
  rw [← f.separate a b,e,constant,Int.mul_zero,Int.add_zero]
  change 40500≤ S (f.movers a b).ls (fun i => S (f.movers a b).ls (fun k => remove a b i.val k.val)) at m
  simp only [r] at m;exact m
theorem balance (h : f.Full a) (q : f.Full b) (i : V) : f.amount a b i=f.amount b a i := by
  have s : (fun k => remove a b i k-remove b a i k)=(fun k => a.A i k-b.A i k) := by
    funext k;unfold remove
    rcases a.bitA i k with u|u <;> rcases b.bitA i k with v|v <;> simp [u,v]
  have t := congrArg (S f.v.ls) s
  rw [sub,sub] at t;have l := h.2.2 i;have m := q.2.2 i;unfold d at l m;unfold amount;omega
theorem listed (h : f.Full a) (i j : V) (e : a.A i j=1) : f.initial i j := by
  exact ⟨fun l => by subst j;rw [a.diag] at e;omega,
    f.eligibleOf a h.2.1 i j e,f.eligibleOf a h.2.1 j i (by rw [a.sym];exact e)⟩
theorem rowCap (h : f.Full a) (q : f.Full b) {s : Mask V} (c : covers s a b) (i : V) :
    2*f.amount a b i≤f.allowance s i := by
  have l := mono f.v.ls (fun j => remove a b i j+remove b a i j) (flag s i) (by
    intro j _
    dsimp only
    by_cases t : a.A i j=b.A i j
    · rw [zeroCost a b i j t,zeroCost b a i j t.symm];unfold flag;split <;> omega
    rw [show flag s i j=1 from if_pos (c i j t)];unfold remove
    rcases a.bitA i j with x|x <;> rcases b.bitA i j with y|y <;> simp [x,y])
  have r := mono f.v.ls (fun j => remove a b i j+b.A i j) (flag f.initial i) (by
    intro j _
    dsimp only [remove,flag];split
    · rcases a.bitA i j with x|x <;> rcases b.bitA i j with y|y <;> simp [x,y]
    · next t =>
        have x := a.bitA i j;have y := b.bitA i j
        rw [x.resolve_right (fun e => t (f.listed h i j e)),y.resolve_right (fun e => t (f.listed q i j e))]
        decide)
  have u := mono f.v.ls (remove a b i) (a.A i) (by
    intro j _;unfold remove
    rcases a.bitA i j with x|x <;> rcases b.bitA i j with y|y <;> simp [x,y])
  rw [add] at l r
  have v := f.balance h q i;have w := h.2.2 i;have z := q.2.2 i
  unfold amount at v;unfold d at w z;unfold allowance widthOf amount;omega
theorem gap (p : f.Panels) (h : f.Full a) (q : f.Full b) (n : a.A≠b.A)
    {s : Mask V} (c : covers s a b) : 81000≤f.budget s := by
  have t := mono f.v.ls (fun i => 2*f.amount a b i) (f.allowance s)
    (fun i _ => f.rowCap h q c i)
  rw [scale] at t;have := f.fullLoss p h q n;unfold budget;omega
theorem globalUnique (p : f.Panels) (m : Nat) (z : f.budget (f.stage f.initial m)<81000)
    (h : f.Full a) (q : f.Full b) : a.A=b.A :=
  Classical.byContradiction (fun n => Int.not_le_of_gt z (f.gap p h q n
    (f.invariant h q (f.start h q) m)))
theorem initialUnique (p : f.Panels) (z : S f.v.ls (f.widthOf f.initial)<134580)
    (h : f.Full a) (q : f.Full b) : a.A=b.A := by
  apply f.globalUnique p 0 _ h q
  have t := mono f.v.ls (f.allowance f.initial) (fun i => 2*(f.widthOf f.initial i-40))
    (by intro i _;unfold allowance;dsimp only;omega)
  rw [scale,sub,constant,f.size] at t
  change S f.v.ls (f.allowance f.initial)<81000;omega
#print axioms fullLoss
#print axioms gap
#print axioms globalUnique
#print axioms initialUnique
theorem viability (h : f.Full a) (i : V) : 40≤f.widthOf f.initial i := by
  have r := mono f.v.ls (a.A i) (flag f.initial i) (by
    intro j _
    rcases a.bitA i j with y|y
    · rw [y];unfold flag;split <;> omega
    · unfold flag;rw [if_pos (f.listed h i j y),y];omega)
  have z := h.2.2 i;unfold d at z;unfold widthOf;omega
theorem uniform (p : f.Panels) (z : ∀ i, f.widthOf f.initial i≤57)
    (h : f.Full a) (q : f.Full b) : a.A=b.A := by
  have t := mono f.v.ls _ (fun _ => 57) (fun i _ => z i)
  rw [constant,f.size] at t
  exact f.initialUnique p (by omega) h q
def tuned (s : Mask V) (i : V) :=
  if f.widthOf s i<34 then 0 else 2*(f.allowance s i/2)
theorem tunedCap (h : f.Full a) (q : f.Full b) {s : Mask V} (c : covers s a b) (i : V) :
    2*f.amount a b i≤f.tuned s i := by
  unfold tuned;split
  · next smallRow =>
      have eq : a.A i=b.A i := by
        funext j
        apply Classical.byContradiction;intro d
        have w := (f.survivor h q c i j d).1
        have m := congrS f.v.ls (flag s i) (fun k => others s i j k+eqI j k) (by
          intro k _
          by_cases e : j=k
          · subst k;simp [flag,others,c i j d,eqI]
          · simp [flag,others,e,eqI])
        rw [add,deltaOne] at m;unfold widthOf at smallRow;omega
      have l := congrS f.v.ls (remove a b i) (fun _ => 0)
        (fun j _ => zeroCost a b i j (congrFun eq j))
      rw [constant] at l;unfold amount;omega
  · have := f.rowCap h q c i;omega
def fee (s : Mask V) := S f.v.ls (f.tuned s)
theorem finalTest (p : f.Panels) (m : Nat) (z : f.fee (f.stage f.initial m)<81000)
    (ha : f.Pack a) (sa : 94080≤f.mass a)
    (hb : f.Pack b) (sb : 94080≤f.mass b) : a.A=b.A := by
  have h := (f.criterion a).mpr ⟨ha,sa⟩
  have q := (f.criterion b).mpr ⟨hb,sb⟩
  apply Classical.byContradiction;intro n
  have r := mono f.v.ls (fun i => 2*f.amount a b i) (f.tuned (f.stage f.initial m))
    (fun i _ => f.tunedCap h q (f.invariant h q (f.start h q) m) i)
  rw [scale] at r;have := f.fullLoss p h q n;unfold fee at z;omega
theorem fork (p : f.Panels) (m : Nat) (z : f.fee (f.stage f.initial m)<81000) :
    (¬∃ g, f.Full g) ∨ (∃ g, f.Full g ∧ ∀ b, f.Full b → g.A=b.A) := by
  by_cases e : ∃ g, f.Full g
  · obtain ⟨g,h⟩ := e
    refine Or.inr ⟨g,h,fun b q => ?_⟩
    obtain ⟨x,y⟩ := (f.criterion g).mp h
    obtain ⟨u,v⟩ := (f.criterion b).mp q
    exact f.finalTest p m z x y u v
  · exact Or.inl e
def certified (s t : Mask V) :=
  ∀ i j, s i j → ¬t i j → f.pivot s i j ∨ f.pivot s j i
def replay : List (Mask V) → Mask V → Prop
  | [], s => s=f.initial
  | r::L, s => replay L r ∧ f.certified r s
theorem replaySound (h : f.Full a) (q : f.Full b) (L : List (Mask V))
    (s : Mask V) (r : f.replay L s) : covers s a b := by
  induction L generalizing s with
  | nil => rw [show s=f.initial from r];exact f.start h q
  | cons t L ih =>
    have c := ih t r.1
    intro i j d
    apply Classical.byContradiction;intro miss
    rcases r.2 i j (c i j d) miss with p|p
    · exact d (f.eliminate h q c i j p)
    · apply d;rw [a.sym,b.sym];exact f.eliminate h q c j i p
theorem certifiedUnique (p : f.Panels) (L : List (Mask V)) (s : Mask V)
    (r : f.replay L s) (z : f.fee s<81000)
    (h : f.Full a) (q : f.Full b) : a.A=b.A := by
  apply Classical.byContradiction;intro n
  have c := f.replaySound h q L s r
  have y := mono f.v.ls (fun i => 2*f.amount a b i) (f.tuned s)
    (fun i _ => f.tunedCap h q c i)
  rw [scale] at y;have := f.fullLoss p h q n;unfold fee at z;omega
theorem exactRow (h : f.Full a) (i : V) (s : f.widthOf f.initial i=40) :
    a.A i=flag f.initial i := by
  apply extSum f.v
  · intro j
    rcases a.bitA i j with e|e
    · rw [e];unfold flag;split <;> omega
    · unfold flag;rw [if_pos (f.listed h i j e),e];omega
  · exact (h.2.2 i).trans s.symm
theorem deterministic (m : ∀ i, f.widthOf f.initial i=40)
    (r : ∀ i, a.A i=flag f.initial i) :
    (∃ b, f.Full b) ↔ f.Pack a := by
  constructor
  · rintro ⟨b,h⟩
    have e : b.A=a.A := funext (fun i => (f.exactRow h i (m i)).trans (r i).symm)
    have u : b=a := by cases b;cases a;congr
    rw [← u];exact ((f.criterion b).mp h).1
  · intro p
    have e : f.d a=fun _ => 40 := by
      funext i;unfold d;rw [r];exact m i
    refine ⟨a,(f.criterion a).mpr ⟨p,?_⟩⟩
    unfold mass;rw [e,constant,f.size];decide
#print axioms viability
#print axioms uniform
#print axioms finalTest
#print axioms fork
#print axioms certifiedUnique
#print axioms deterministic
end Frame
end
end Residue

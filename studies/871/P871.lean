import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
namespace S871
open Classical
noncomputable section
variable {V : Type}
structure Space (V : Type) where
  all : List V
  nd : all.Nodup
  full : ∀ x, x ∈ all

def bit (p : Prop) : Nat := if p then 1 else 0
theorem yes {p : Prop} (h : p) : bit p = 1 := if_pos h
theorem no {p : Prop} (h : ¬ p) : bit p = 0 := if_neg h
theorem bitMax (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> omega
theorem bitLe {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases u : p
  · rw [yes u,yes (h u)]; omega
  · rw [no u];omega

namespace Space
variable (w : Space V)
def tot (f : V → Nat) := (w.all.map f).sum
def card (p : V → Prop) := w.tot (fun x => bit (p x))
theorem mono {f g : V → Nat} (h : ∀ x, f x ≤ g x) : w.tot f ≤ w.tot g := by
  unfold tot
  induction w.all with
  | nil => simp
  | cons a l ih => simpa using Nat.add_le_add (h a) ih
theorem add (f g : V → Nat) : w.tot (fun x => f x+g x) = w.tot f+w.tot g := by
  unfold tot
  induction w.all with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons]; omega
theorem times (a : Nat) (f : V → Nat) : w.tot (fun x => a*f x) = a*w.tot f := by
  unfold tot
  induction w.all with
  | nil => simp
  | cons x l ih => simp [ih,Nat.mul_add]
@[simp] theorem zero : w.tot (fun _ => 0) = 0 := by
  unfold tot
  induction w.all with
  | nil => rfl
  | cons a l ih => simpa using ih
theorem flip (f : V → V → Nat) :
    w.tot (fun x => w.tot (f x)) = w.tot (fun y => w.tot (fun x => f x y)) := by
  suffices ∀ l : List V, (l.map (fun x => w.tot (f x))).sum =
      w.tot (fun y => (l.map (fun x => f x y)).sum) from this w.all
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih];exact (w.add _ _).symm
theorem single (a : V) : w.card (fun x => x=a) = 1 := by
  have all : ∀ l : List V, l.Nodup →
      (l.map (fun x => bit (x=a))).sum = bit (a ∈ l) := by
    intro l
    induction l with
    | nil => simp [bit]
    | cons x l ih =>
      intro nd
      obtain ⟨e,d⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,List.sum_cons,ih d,List.mem_cons]
      by_cases h : x=a
      · subst x; simp [bit,e]
      · simp [bit,h,Ne.symm h]
  exact (all w.all w.nd).trans (yes (w.full _))
theorem sub {p q : V → Prop} (h : ∀ x, p x → q x) : w.card p ≤ w.card q :=
  w.mono (fun x => bitLe (h x))
theorem part (p q : V → Prop) :
    w.card (fun x => p x ∧ q x) + w.card (fun x => p x ∧ ¬ q x) = w.card p := by
  unfold card
  rw [←w.add]
  apply congrArg w.tot
  funext x
  by_cases h : q x <;> simp [h,bit]
theorem one {p : V → Prop} {a : V} (h : p a) : 1 ≤ w.card p := by
  rw [←w.single a];exact w.sub (fun x e => e.symm ▸ h)
theorem pick {p : V → Prop} (h : 0 < w.card p) : ∃ x, p x := by
  apply byContradiction
  intro e
  have z : w.card p ≤ w.tot (fun _ => 0) := w.mono (fun x => by
    rw [no (show ¬ p x from fun t => e ⟨x,t⟩)];omega)
  rw [w.zero] at z;omega
theorem drop (p : V → Prop) {x : V} (e : p x) :
    w.card (fun y => p y ∧ y≠x)+1 = w.card p := by
  have a := w.part p (fun y => y=x)
  have b : w.card (fun y => p y ∧ y=x) = 1 := by
    rw [← w.single x];exact Nat.le_antisymm (w.sub (fun _ h => h.2))
      (w.sub (fun _ h => ⟨h.symm ▸ e,h⟩))
  rw [b,Nat.add_comm] at a;exact a
theorem only {p : V → Prop} {x y : V} (a : p x) (b : p y) (h : w.card p ≤ 1) : x=y := by
  apply byContradiction
  intro n
  have c := w.drop p b
  have d := w.one (p:=fun t => p t ∧ t≠y) ⟨a,n⟩
  omega
theorem sameSize {p q : V → Prop} (h : ∀ x, p x → q x) (g : w.card q ≤ w.card p) :
    ∀ x, q x → p x := by
  intro x a
  apply byContradiction
  intro n
  have u := w.drop q a
  have s : w.card p ≤ w.card (fun y => q y ∧ y≠x) :=
    w.sub (fun y b => ⟨h y b,fun l => n (l ▸ b)⟩)
  omega
theorem minimum (p : V → Prop) (f : V → Nat) (e : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → f x ≤ f y := by
  suffices ∀ k, (∃ x, p x ∧ f x ≤ k) → ∃ x, p x ∧ ∀ y, p y → f x ≤ f y by
    obtain ⟨x,a⟩ := e;exact this _ ⟨x,a,Nat.le_refl _⟩
  intro k
  induction k with
  | zero => rintro ⟨x,a,b⟩;exact ⟨x,a,fun _ _ => by omega⟩
  | succ k ih =>
    rintro ⟨x,a,b⟩
    by_cases h : ∃ y, p y ∧ f y ≤ k
    · exact ih h
    · exact ⟨x,a,fun y g => by have t : ¬ f y ≤ k := fun d => h ⟨y,g,d⟩; omega⟩

-- Disjoint fibres in a common set. Also used with the two index sets exchanged.
theorem pack {p : V → Prop} {q : V → V → Prop} {s : V → Prop}
    (inc : ∀ x y, p x → q x y → s y)
    (dis : ∀ x z y, p x → p z → q x y → q z y → x=z) :
    w.tot (fun x => bit (p x)*w.card (q x)) ≤ w.card s := by
  unfold card
  simp only [← w.times]
  rw [w.flip (fun x y => bit (p x)*bit (q x y))]
  apply w.mono
  intro y
  by_cases g : ∃ x, p x ∧ q x y
  · obtain ⟨x,a,b⟩ := g
    rw [yes (inc x y a b),←w.single x]
    apply w.mono
    intro z
    by_cases h : p z
    · by_cases r : q z y
      · rw [yes h, yes r, yes (dis z x y h a r b)];omega
      · simp [no r]
    · simp [no h]
  · have t : w.tot (fun x => bit (p x)*bit (q x y)) = 0 := by
      rw [←w.zero]
      apply congrArg w.tot
      funext x
      by_cases h : p x
      · simp [no (show ¬q x y from fun a => g ⟨x,h,a⟩)]
      · simp [no h]
    exact Nat.le_trans (Nat.le_of_eq t) (Nat.zero_le _)
theorem lower {p : V → Prop} {f : V → Nat} {n : Nat} (h : ∀ x, p x → n ≤ f x) :
    n*w.card p ≤ w.tot (fun x => bit (p x)*f x) := by
  unfold card
  rw [← w.times]
  apply w.mono
  intro x
  by_cases g : p x
  · simpa [yes g] using h x g
  · simp [no g]
end Space

structure Moore {V : Type} (w : Space V) where
  A : V → V → Prop
  sym : ∀ {x y}, A x y → A y x
  loop : ∀ {x}, ¬ A x x
  deg : ∀ x, w.card (A x) = 57
  tri : ∀ {x y z}, A x y → A x z → ¬A y z
  unique : ∀ {x y a b}, x≠y → A x a → A y a → A x b → A y b → a=b
  meet : ∀ {x y}, x≠y → ¬A x y → ∃ z, A x z ∧ A y z

variable {w : Space V}
namespace Moore
variable (G : Moore w)
def row (T : V → Prop) (u x : V) := G.A u x ∧ T x
def out (T : V → Prop) (u x : V) := G.A u x ∧ ¬T x
def d (T : V → Prop) (u : V) := w.card (G.row T u)
theorem divide (T : V → Prop) (u : V) :
    G.d T u + w.card (G.out T u) = 57 := (w.part (G.A u) T).trans (G.deg u)
theorem ne {x y : V} (h : G.A x y) : x≠y :=
  fun e => G.loop (e ▸ h)
theorem low {T : V → Prop} {u x : V} (a : G.A u x) (b : T x) :
    1 ≤ G.d T u := w.one (p:=G.row T u) ⟨a,b⟩
theorem nb {T : V → Prop} {u : V} (h : 0 < G.d T u) : ∃ x, G.A u x ∧ T x :=
  w.pick (p:=G.row T u) h
theorem sole {T : V → Prop} {u x y : V} (d : G.d T u ≤ 1)
    (a : G.A u x) (b : T x) (c : G.A u y) (e : T y) : x=y :=
  w.only (p:=G.row T u) ⟨a,b⟩ ⟨c,e⟩ d
def cost (T : V → Prop) (p : V → Prop) := w.tot (fun x => bit (p x)*G.d T x)
theorem price {T p : V → Prop} {n : Nat} (h : ∀ x, p x → n ≤ G.d T x) :
    n*w.card p ≤ G.cost T p := w.lower h
theorem splitCost (T p q : V → Prop) :
    G.cost T (fun x => p x ∧ q x) + G.cost T (fun x => p x ∧ ¬q x) = G.cost T p := by
  unfold cost
  rw [←w.add]
  apply congrArg w.tot
  funext x
  by_cases g : q x <;> simp [bit,g]
theorem budget {T : V → Prop} {u : V} (tu : T u) :
    G.cost T (G.row T u) + G.cost T (G.out T u) + G.d T u ≤ w.card T + 56 := by
  let q := fun x y => G.row T x y ∧ y ≠ u
  let S := fun y => (T y ∧ y≠u) ∧ ¬ G.A u y
  have s : w.card S + G.d T u + 1 = w.card T := by
    have h := w.part (fun y => T y ∧ y≠u) (G.A u)
    have l : w.card (fun y => (T y ∧ y≠u) ∧ G.A u y) = G.d T u :=
      Nat.le_antisymm (w.sub (fun y t => ⟨t.2,t.1.1⟩))
        (w.sub (fun y t => ⟨⟨t.2,Ne.symm (G.ne t.1)⟩,t.1⟩))
    rw [l,Nat.add_comm] at h
    exact (congrArg (· + 1) h).trans (w.drop T tu)
  have h := w.pack (p:=G.A u) (q:=q) (s:=S)
    (fun x y e b => ⟨⟨b.1.2,b.2⟩,fun t => G.tri e t b.1.1⟩)
    (fun x z y a b k l => G.unique (Ne.symm k.2) a (G.sym k.1.1) b (G.sym l.1.1))
  have m : G.cost T (G.A u) =
      w.tot (fun x => bit (G.A u x)*w.card (q x)) + 57 := by
    rw [←G.deg u]
    unfold cost
    change _ = _ + w.tot (fun y => bit (G.A u y))
    rw [←w.add]
    apply congrArg w.tot
    funext x
    by_cases f : G.A u x
    · have t := w.drop (G.row T x) (x:=u) ⟨G.sym f,tu⟩
      simpa [yes f,q,d] using t.symm
    · simp [no f]
  have p : G.cost T (G.row T u) + G.cost T (G.out T u) = G.cost T (G.A u) :=
    G.splitCost T (G.A u) T
  omega

variable {G} {H : Moore w} {T : V → Prop}
def Agree (G H : Moore w) (T : V → Prop) :=
  ∀ x y, ¬ T x → ¬ T y → (G.A x y ↔ H.A x y)
def Fit (G H : Moore w) (T : V → Prop) (u v : V) :=
  ∀ x, ¬ T x → (G.A u x ↔ H.A v x)
def Stuck (G H : Moore w) (T : V → Prop) :=
  ∀ u v, T u → T v → ¬G.Fit H T u v

theorem transfer (ag : G.Agree H T) {x : V} (nx : ¬T x) : G.d T x = H.d T x := by
  have e : G.out T x = H.out T x := by
    funext y
    exact propext ⟨fun a => ⟨(ag x y nx a.2).mp a.1,a.2⟩,
      fun a => ⟨(ag x y nx a.2).mpr a.1,a.2⟩⟩
  have a := G.divide T x
  have b := H.divide T x
  rw [e] at a
  omega

theorem pair (ag : G.Agree H T) {u x y : V} (tu : T u)
    (a : G.out T u x) (b : G.out T u y) (n : x≠y) :
    ∃ z, H.A x z ∧ T z ∧ H.A y z := by
  obtain ⟨z,k,l⟩ := H.meet n (fun t => G.tri a.1 b.1 ((ag x y a.2 b.2).mpr t))
  refine ⟨z,k,?_,l⟩
  apply byContradiction
  intro r
  exact r ((G.unique n (G.sym a.1) (G.sym b.1) ((ag x z a.2 r).mpr k)
    ((ag y z b.2 r).mpr l)) ▸ tu)


theorem cheapCore {u : V} (tu : T u) (small : w.card T ≤ 111)
    (mn : ∀ x, T x → G.d T u ≤ G.d T x) :
    G.d T u ≤ 12 ∧ G.cost T (G.out T u) ≤ 167 ∧
    (3*w.card (G.out T u) ≤ G.cost T (G.out T u)+3 →
      w.card T=111 ∧ G.d T u=1 ∧
      ∀ x, G.A u x → T x → G.d T x=1) := by
  have h := G.budget tu
  have r := G.divide T u
  have p : G.d T u * G.d T u ≤ G.cost T (G.row T u) :=
    G.price (fun x e => mn x e.2)
  have b : G.d T u ≤ 12 := by
    apply byContradiction
    intro a
    have v := Nat.mul_le_mul (show 13 ≤ G.d T u by omega) (show 13 ≤ G.d T u by omega)
    omega
  have st : 2*G.d T u ≤ G.d T u * G.d T u ∨ G.d T u = 1 := by
    by_cases v : 2 ≤ G.d T u
    · exact Or.inl (Nat.mul_le_mul_right _ v)
    · rcases Nat.eq_zero_or_pos (G.d T u) with z|z
      · left;rw [z];omega
      · right;omega
  -- A zero internal degree requires a separate one-unit slack.
  refine ⟨b,?_,?_⟩
  · by_cases z : G.d T u=0
    · have l : G.cost T (G.out T u) ≤ 167 := by omega
      omega
    · omega
  intro a
  have j : G.d T u=1 := by omega
  rw [j] at p
  refine ⟨by omega,j,?_⟩
  intro x e t
  have m : G.d T x * G.d T u ≤ G.cost T (G.row T u) := by
    apply G.price
    intro y g
    rw [G.sole (Nat.le_of_eq j) g.1 g.2 e t]
    exact Nat.le_refl _
  rw [j,Nat.mul_one] at m
  have k := mn x t
  omega

theorem missing (st : G.Stuck H T) {u v : V} (tu : T u) (tv : T v)
    (mn : G.d T u ≤ H.d T v) :
    ∃ x, G.out T u x ∧ ¬H.A v x := by
  apply byContradiction
  intro h
  have p : ∀ x, G.out T u x → H.out T v x :=
    fun x t => ⟨byContradiction (fun n => h ⟨x,t,n⟩),t.2⟩
  have q := w.sameSize p (by have a := G.divide T u; have b := H.divide T v; omega)
  exact st u v tu tv (fun x nx => ⟨fun e => (p x ⟨e,nx⟩).1,fun e => (q x ⟨e,nx⟩).1⟩)

theorem twice (ag : G.Agree H T) (st : G.Stuck H T) {u : V} (tu : T u)
    (mn : ∀ v, T v → G.d T u ≤ H.d T v) (size : 1 < w.card (G.out T u))
    (x : V) (a : G.out T u x) : 2 ≤ G.d T x := by
  have l := w.drop (G.out T u) a
  obtain ⟨y,g,n⟩ := w.pick (p:=fun y => G.out T u y ∧ y≠x) (by omega)
  obtain ⟨v,j,t,_⟩ := pair ag tu a g (Ne.symm n)
  obtain ⟨z,b,k⟩ := missing st tu t (mn _ t)
  have nz : x≠z := fun e => k (e ▸ H.sym j)
  obtain ⟨s,h,d,m⟩ := pair ag tu a b nz
  rw [transfer ag a.2]
  apply byContradiction
  intro bad
  have eq := H.sole (by omega : H.d T x ≤ 1) h d j t
  exact k (eq ▸ H.sym m)

-- For x outside a line, distinct points of the line use distinct centres.
theorem rich (ag : G.Agree H T) {u v x : V} (tu : T u)
    (a : G.out T u x) (f : ¬H.A v x) :
    w.card (fun y => G.out T u y ∧ H.A v y) ≤ G.d T x := by
  let L := fun y => G.out T u y ∧ H.A v y
  let q := fun y z => H.row T x z ∧ H.A y z
  have p := w.pack (p:=L) (q:=q) (s:=H.row T x)
    (fun _ _ _ k => k.1) (by
      intro b c t g h j k
      exact H.unique (show v≠t from fun e => f (e.symm ▸ H.sym j.1.1))
        g.2 (H.sym j.2) h.2 (H.sym k.2))
  have lo : 1*w.card L ≤ w.tot (fun y => bit (L y)*w.card (q y)) := by
    apply w.lower
    intro y g
    obtain ⟨z,j,t,k⟩ := pair ag tu a g.1 (fun e => f (e.symm ▸ g.2))
    exact w.one (a:=z) ⟨⟨j,t⟩,k⟩
  rw [Nat.one_mul] at lo
  rw [transfer ag a.2]
  exact Nat.le_trans lo p

theorem longLine (ag : G.Agree H T) {u : V} (tu : T u)
    (size : 45 ≤ w.card (G.out T u)) (cap : G.cost T (G.out T u) ≤ 167) :
    ∃ v, T v ∧ 4 ≤ w.card (fun y => G.out T u y ∧ H.A v y) := by
  let X := G.out T u
  obtain ⟨x,a,c⟩ : ∃ x, X x ∧ G.d T x ≤ 3 := by
    apply byContradiction
    intro bad
    have l : 4*w.card X ≤ G.cost T X := by
      apply G.price
      intro x h
      exact Nat.le_of_not_lt (fun g => bad ⟨x,h,by omega⟩)
    unfold X at l;omega
  apply byContradiction
  intro noLine
  let f := fun z y => bit (H.row T x z) * bit (X y ∧ H.A z y)
  have p : w.tot (fun z => w.tot (f z)) ≤ 3*H.d T x := by
    unfold d Space.card
    rw [←w.times]
    apply w.mono
    intro z
    have t : w.tot (f z) = bit (H.row T x z)*w.card (fun y => X y ∧ H.A z y) :=
      w.times _ _
    rw [t]
    by_cases b : H.row T x z
    · have q : ¬ 4 ≤ w.card (fun y => X y ∧ H.A z y) := fun j => noLine ⟨z,b.2,j⟩
      rw [yes b,Nat.one_mul,Nat.mul_one];omega
    · simp [no b]
  have d : w.card (fun y => X y ∧ y≠x) ≤ w.tot (fun y => w.tot (fun z => f z y)) := by
    apply w.mono
    intro y
    by_cases b : X y ∧ y≠x
    · obtain ⟨z,i,t,h⟩ := pair ag tu a b.1 (Ne.symm b.2)
      rw [yes b,←w.single z]
      apply w.mono
      intro k
      by_cases e : k=z
      · subst k
        unfold f
        rw [yes (show H.row T x z from ⟨i,t⟩), yes (show X y ∧ H.A z y from ⟨b.1,H.sym h⟩)]
        exact Nat.le_trans (bitMax _) (by decide)
      · rw [no e];omega
    · rw [no b];omega
  rw [w.flip f,←transfer ag a.2] at p
  have r := w.drop X a
  unfold X at *
  omega


theorem lineCost (m s : Nat) (a : 4≤m) (b : 1≤s) :
    3*(m+s)+s ≤ 2*m + m*s + 4 := by
  have h := Nat.mul_le_mul_right (s-1) a
  have e := Nat.sub_add_cancel b
  have p := congrArg (fun z => m*z) e
  simp only [Nat.mul_add,Nat.mul_one] at p
  omega

def Hub (G : Moore w) (T : V → Prop) (x : V) := ¬T x ∧ 55 = G.d T x

theorem boundary (ag : G.Agree H T) (st : G.Stuck H T)
    (small : w.card T ≤ 111) {u : V} (tu : T u)
    (mn : ∀ v, T v → G.d T u ≤ G.d T v) (mx : ∀ v, T v → G.d T u ≤ H.d T v) :
    w.card T=111 ∧ G.d T u=1 ∧ (∀ x, G.A u x → T x → G.d T x=1) ∧
    ∃ x, G.A u x ∧ G.Hub T x := by
  obtain ⟨a,b,forced⟩ := cheapCore tu small mn
  have k := G.divide T u
  obtain ⟨v,tv,sz⟩ := longLine ag tu (by omega) b
  obtain ⟨z,q,h⟩ := missing st tu tv (mx v tv)
  let X := G.out T u
  let L := fun x => X x ∧ H.A v x
  let D := fun x => X x ∧ ¬H.A v x
  have m : 4≤w.card L := sz
  have s : 1≤w.card D := w.one (a:=z) ⟨q,h⟩
  have p : 2*w.card L ≤ G.cost T L := G.price
    (fun x hx => twice ag st tu mx (by omega) x hx.1)
  have r : w.card L*w.card D ≤ G.cost T D := G.price
    (fun x hx => rich ag tu hx.1 hx.2)
  have d : w.card L+w.card D = w.card (G.out T u) := w.part X (H.A v)
  have f : G.cost T L + G.cost T D = G.cost T (G.out T u) := G.splitCost T X (H.A v)
  have bound := lineCost _ _ m s
  obtain ⟨val,one,neigh⟩ := forced (by omega)
  have g := G.budget tu
  have single : 1 * G.d T u ≤ G.cost T (G.row T u) :=
    G.price (fun x hx => by have e := mn x hx.2;omega)
  have zc : w.card L ≤ G.d T z := rich ag tu q h
  have ds : w.card D=1 := by omega
  have zd : G.d T z * w.card D ≤ G.cost T D := G.price (by
    intro y hy
    have eq := w.only (p:=D) hy (show D z from ⟨q,h⟩) (by omega)
    rw [eq];exact Nat.le_refl _)
  rw [ds,Nat.mul_one] at zd
  exact ⟨val,one,neigh,z,q.1,q.2,by omega⟩

-- The two long rows exhaust almost all the missing vertices.
theorem commonCap {x y : V} (G : Moore w) (T : V → Prop) (n : x≠y) :
    w.card (fun a => T a ∧ G.A x a ∧ G.A y a) ≤ 1 := by
  let p := fun a => T a ∧ G.A x a ∧ G.A y a
  by_cases e : ∃ z, p z
  · obtain ⟨z,h⟩ := e
    rw [←w.single z]
    exact w.sub (fun a t => G.unique n t.2.1 t.2.2 h.2.1 h.2.2)
  · apply Nat.le_of_not_lt
    intro g
    exact e (w.pick (p:=p) (Nat.lt_trans (by decide : 0 < 1) g))

def away (G : Moore w) (T : V → Prop) (x y a : V) :=
  T a ∧ ¬G.A x a ∧ ¬G.A y a
theorem gap (G : Moore w) (T : V → Prop) (x y : V) :
    G.d T x + G.d T y + w.card (G.away T x y) =
    w.card T + w.card (fun a => T a ∧ G.A x a ∧ G.A y a) := by
  unfold d Space.card
  rw [←w.add,←w.add,←w.add]
  apply congrArg w.tot
  funext a
  by_cases e : T a <;> by_cases g : G.A x a <;> by_cases h : G.A y a <;>
    simp [row,away,bit,e,g,h]
theorem twoHubs (small : w.card T ≤ 111) {x y : V} (n : x≠y)
    (a : G.Hub T x) (b : G.Hub T y) :
    w.card (G.away T x y) ≤ 2 ∧
    ∀ z, G.Hub T z → z=x ∨ z=y := by
  have l := G.gap T x y
  have r := G.commonCap T n
  have size : w.card (G.away T x y) ≤ 2 := by have c := a.2;have d := b.2;omega
  refine ⟨size,?_⟩
  intro z h
  by_cases e : z=x
  · exact Or.inl e
  by_cases f : z=y
  · exact Or.inr f
  have cap : G.d T z ≤ w.card (fun t => T t ∧ G.A z t ∧ G.A x t) +
      w.card (fun t => T t ∧ G.A z t ∧ G.A y t) + w.card (G.away T x y) := by
    unfold d Space.card
    rw [←w.add,←w.add]
    apply w.mono
    intro t
    by_cases o : T t <;> by_cases v : G.A z t <;> by_cases i : G.A x t <;>
      by_cases j : G.A y t <;> simp [bit,row,away,o,v,i,j]
  have u := G.commonCap T e
  have v := G.commonCap T f
  have c := h.2
  omega

structure Rigid (G : Moore w) (T : V → Prop) (x y : V) : Prop where
  size : w.card T=111
  diff : x≠y
  first : G.Hub T x
  second : G.Hub T y
  pos : ∀ a, T a → 1≤G.d T a
  lock : ∀ a, T a → G.d T a=1 →
    (∀ b, G.A a b → T b → G.d T b=1) ∧ (G.A x a ∨ G.A y a)

theorem makeRigid (ag : G.Agree H T) (st : G.Stuck H T)
    (small : w.card T ≤ 111) {u : V} (tu : T u)
    (mn : ∀ v, T v → G.d T u ≤ G.d T v) (mx : ∀ v, T v → G.d T u ≤ H.d T v) :
    ∃ x y, G.Rigid T x y := by
  obtain ⟨size,one,nd,x,ux,hx⟩ := boundary ag st small tu mn mx
  have anyOne : ∀ a, T a → G.d T a=1 →
      (∀ b, G.A a b → T b → G.d T b=1) ∧ ∃ z, G.A a z ∧ G.Hub T z := by
    intro a ta e
    exact (boundary ag st small ta
      (fun v tv => by have l := mn v tv;omega)
      (fun v tv => by have l := mx v tv;omega)).2.2
  obtain ⟨v,uv,tv⟩ := G.nb (by omega : 0 < G.d T u)
  obtain ⟨_,y,vy,hy⟩ := anyOne v tv (nd v uv tv)
  have n : x≠y := fun e => G.tri uv ux (e.symm ▸ vy)
  refine ⟨x,y,size,n,hx,hy,fun a t => by have p := mn a t;omega,?_⟩
  intro a t d
  obtain ⟨q,z,az,hz⟩ := anyOne a t d
  refine ⟨q,?_⟩
  rcases (twoHubs small n hx hy).2 z hz with rfl|rfl
  · exact Or.inl (G.sym az)
  · exact Or.inr (G.sym az)


namespace Rigid
variable {x y : V} (R : G.Rigid T x y)
include R
theorem next {a b : V} (ta : T a) (ab : G.A a b) (tb : T b)
    (q : 2≤G.d T a) : 2≤G.d T b ∧ ∃ c, T c ∧ G.A b c ∧ c≠a := by
  have g := R.pos b tb
  have m : 2≤G.d T b := by
    apply Nat.le_of_not_lt
    intro h
    have z := (R.lock b tb (by omega)).1 a (G.sym ab) ta
    omega
  have u := w.drop (G.row T b) (x:=a) ⟨G.sym ab,ta⟩
  unfold d at m
  obtain ⟨c,f,n⟩ := w.pick (p:=fun c => G.row T b c ∧ c≠a) (by omega)
  exact ⟨m,c,f.2,f.1,n⟩

theorem heavy {a : V} (a0 : G.away T x y a) : 2≤G.d T a := by
  have h := R.pos a a0.1
  apply Nat.le_of_not_lt
  intro t
  exact (R.lock a a0.1 (by omega)).2.elim a0.2.1 a0.2.2

theorem apart {r : V} (tr : T r) (xr : G.A x r) (yr : G.A y r) : False := by
  have near : ∀ a, T a → G.A r a → G.away T x y a :=
    fun a ta e => ⟨ta,fun t => G.tri xr t e,fun t => G.tri yr t e⟩
  obtain ⟨a,ra,ta⟩ := G.nb (R.pos r tr)
  have aa := near a ta ra
  have hi := R.heavy aa
  obtain ⟨_,b,tb,rb,ba⟩ := R.next ta (G.sym ra) tr hi
  have bb := near b tb rb
  have o := w.drop (G.row T a) (x:=r) ⟨G.sym ra,tr⟩
  unfold d at hi
  obtain ⟨c,hc,n⟩ := w.pick (p:=fun c => G.row T a c ∧ c≠r) (by omega)
  have cc : G.away T x y c := by
    refine ⟨hc.2,?_,?_⟩
    · intro g
      have e : x≠a := fun l => R.first.1 (l.symm ▸ ta)
      exact n (G.unique e g hc.1 xr (G.sym ra))
    · intro g
      have e : y≠a := fun l => R.second.1 (l.symm ▸ ta)
      exact n (G.unique e g hc.1 yr (G.sym ra))
  have cap := (twoHubs (Nat.le_of_eq R.size) R.diff R.first R.second).1
  have cut := w.drop (G.away T x y) aa
  have eq := w.only (p:=fun t => G.away T x y t ∧ t≠a)
    ⟨bb,ba⟩ ⟨cc,Ne.symm (G.ne hc.1)⟩ (by omega)
  exact G.tri ra rb (eq.symm ▸ hc.1)

theorem impossible : False := by
  have z : w.card (fun a => T a ∧ G.A x a ∧ G.A y a) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro t
    obtain ⟨r,tr,xr,yr⟩ := w.pick t
    exact R.apart tr xr yr
  have cap := G.gap T x y
  rw [R.size,←R.first.2,←R.second.2,z] at cap
  obtain ⟨a,aa⟩ := w.pick (p:=G.away T x y) (by omega)
  have side : ∀ b, T b → b≠a → G.A x b ∨ G.A y b := by
    intro b tb n
    apply byContradiction
    intro h
    exact n (w.only (p:=G.away T x y) ⟨tb,fun e => h (.inl e),fun e => h (.inr e)⟩ aa (by omega))
  have hi := R.heavy aa
  obtain ⟨b,ab,tb⟩ := G.nb (Nat.lt_of_lt_of_le (by decide : 0<2) hi)
  obtain ⟨hb,c,tc,bc,ca⟩ := R.next aa.1 ab tb hi
  obtain ⟨_,f,tf,cf,fb⟩ := R.next tb bc tc hb
  have fa : f≠a := fun e => G.tri (G.sym ab) bc (e ▸ G.sym cf)
  have skip : ∀ z, ¬ T z → G.A z b → ¬G.A z f := by
    intro t ht k m
    exact fb (G.unique (show t≠c from fun e => ht (e.symm ▸ tc)) m cf k (G.sym bc))
  rcases side c tc ca with g|g
  · exact skip y R.second.1 ((side b tb (Ne.symm (G.ne ab))).resolve_left
      (fun e => G.tri e g bc)) ((side f tf fa).resolve_left (fun e => G.tri g e cf))
  · exact skip x R.first.1 ((side b tb (Ne.symm (G.ne ab))).resolve_right
      (fun e => G.tri e g bc)) ((side f tf fa).resolve_right (fun e => G.tri g e cf))
end Rigid

theorem extendOne (ag : G.Agree H T) (small : w.card T ≤ 111) (pos : 0<w.card T) :
    ∃ u v, T u ∧ T v ∧ G.Fit H T u v := by
  apply byContradiction
  intro bad
  obtain ⟨u,tu,p⟩ := Space.minimum T (G.d T) (w.pick pos)
  obtain ⟨v,tv,q⟩ := Space.minimum T (H.d T) (w.pick pos)
  have st : G.Stuck H T := fun x y a b f => bad ⟨x,y,a,b,f⟩
  rcases Nat.le_total (G.d T u) (H.d T v) with h|h
  · obtain ⟨_,_,r⟩ := makeRigid ag st small tu p (fun y t => Nat.le_trans h (q y t))
    exact r.impossible
  · have ar : H.Agree G T := fun x y a b => (ag x y a b).symm
    have sr : H.Stuck G T := fun x y a b f => st y x b a (fun z e => (f z e).symm)
    obtain ⟨_,_,r⟩ := makeRigid ar sr small tv q (fun y t => Nat.le_trans h (p y t))
    exact r.impossible


-- A swap changes the labels of the second graph, preserving degrees.
def sw (u v x : V) := if x=u then v else if x=v then u else x
theorem swSelf (u v : V) : sw u v u=v := by simp [sw]
theorem swOther (u v : V) : sw u v v=u := by
  by_cases h : v=u <;> simp [sw,h]
theorem twiceSw (u v x : V) : sw u v (sw u v x)=x := by
  by_cases h : x=u
  · rw [h,swSelf,swOther]
  by_cases e : x=v
  · rw [e,swOther,swSelf]
  simp [sw,h,e]
theorem injSw {u v x y : V} (h : sw u v x=sw u v y) : x=y :=
  (twiceSw u v x).symm.trans ((congrArg (sw u v) h).trans (twiceSw u v y))

theorem cardSw (u v : V) (p : V → Prop) : w.card (fun x => p (sw u v x))=w.card p := by
  by_cases e : u=v
  · subst v; have z : sw u u = id := by funext x; by_cases h : x=u <;> simp [sw,h]
    rw [z];rfl
  let f := fun x => bit (p (sw u v x))
  let g := fun x => bit (p x)
  have k : w.tot f + (g u*w.card (fun x => x=u) + g v*w.card (fun x => x=v)) =
      w.tot g + (g v*w.card (fun x => x=u) + g u*w.card (fun x => x=v)) := by
    unfold Space.card
    simp only [←w.times,←w.add]
    apply congrArg w.tot
    funext x
    by_cases l : x=u
    · subst x; simp [f,g,swSelf,yes,no e,Nat.add_comm]
    by_cases r : x=v
    · subst x; simp [f,g,swOther,yes,no (Ne.symm e),Nat.add_comm]
    simp [f,g,sw,l,r,bit]
  rw [w.single,w.single] at k
  change w.tot f = w.tot g
  omega

def renamed (H : Moore w) (u v : V) : Moore w where
  A x y := H.A (sw u v x) (sw u v y)
  sym h := H.sym h
  loop := H.loop
  deg x := (cardSw u v (H.A (sw u v x))).trans (H.deg _)
  tri h k := H.tri h k
  unique n a b c d := injSw (H.unique (fun e => n (injSw e)) a b c d)
  meet := by
    intro x y n a
    obtain ⟨z,b,c⟩ := H.meet (show sw u v x≠sw u v y from fun e => n (injSw e)) a
    exact ⟨sw u v z,by rw [twiceSw]; exact b,by rw [twiceSw]; exact c⟩

structure Iso (G H : Moore w) (f : V → V) : Prop where
  inj : ∀ {x y}, f x=f y → x=y
  onto : ∀ y, ∃ x, f x=y
  edge : ∀ x y, G.A x y ↔ H.A (f x) (f y)
def Fix (T : V → Prop) (f : V → V) := ∀ x, ¬T x → f x=x

theorem extend (ag : G.Agree H T) (small : w.card T ≤ 111) :
    ∃ f, G.Iso H f ∧ Fix T f := by
  suffices ∀ n, ∀ (K : Moore w) (D : V → Prop), w.card D ≤ n → w.card D ≤ 111 →
      G.Agree K D → ∃ f, G.Iso K f ∧ Fix D f from this 111 H T small small ag
  intro n
  induction n with
  | zero =>
    intro K D cap _ eq
    have all : ∀ x, ¬D x := fun x h => by have z := w.one (p:=D) h;omega
    exact ⟨id,⟨fun h => h,fun y => ⟨y,rfl⟩,fun x y => eq x y (all x) (all y)⟩,fun _ _ => rfl⟩
  | succ n ih =>
    intro K D cap b eq
    by_cases k : w.card D ≤ n
    · exact ih K D k b eq
    obtain ⟨u,v,a,c,j⟩ := extendOne eq b (by omega)
    let S := fun x => D x ∧ x≠u
    have cut : w.card S + 1 = w.card D := w.drop D a
    have z : ∀ x, ¬D x → sw u v x=x := by
      intro x h
      simp [sw,show x≠u from fun f => h (f.symm ▸ a),show x≠v from fun f => h (f.symm ▸ c)]
    have step : G.Agree (K.renamed u v) S := by
      intro x y hx hy
      change G.A x y ↔ K.A (sw u v x) (sw u v y)
      by_cases i : x=u
      · subst x;rw [swSelf]
        by_cases l : y=u
        · subst y;rw [swSelf];exact iff_of_false G.loop K.loop
        have d : ¬D y := fun e => hy ⟨e,l⟩
        rw [z _ d];exact j y d
      have d : ¬D x := fun e => hx ⟨e,i⟩
      rw [z _ d]
      by_cases l : y=u
      · subst y;rw [swSelf]
        exact ⟨fun h => K.sym ((j x d).mp (G.sym h)),fun h => G.sym ((j x d).mpr (K.sym h))⟩
      have t : ¬D y := fun e => hy ⟨e,l⟩
      rw [z _ t];exact eq x y d t
    obtain ⟨f,o,r⟩ := ih _ S (by omega) (by omega) step
    refine ⟨fun x => sw u v (f x),⟨fun e => o.inj (injSw e),?_,o.edge⟩,?_⟩
    · intro y
      obtain ⟨x,h⟩ := o.onto (sw u v y)
      exact ⟨x,by rw [h,twiceSw]⟩
    · intro x d
      change sw u v (f x)=x
      rw [r x (fun e => d e.1),z x d]

theorem uniqueIso {f g : V → V} (i : G.Iso H f) (j : G.Iso H g) (T : V → Prop)
    (size : w.card T ≤ 114) (eq : ∀ x, ¬T x → f x=g x) : f=g := by
  let M := fun x => f x≠g x
  by_cases p : ∃ x, M x
  · obtain ⟨a,t,m⟩ := Space.minimum M (G.d M) p
    have cut : w.card M ≤ w.card T :=
      w.sub (fun x n => byContradiction (fun h => n (eq x h)))
    have lim := G.budget t
    have d : G.d M a * G.d M a ≤ G.cost M (G.row M a) :=
      G.price (fun x e => m x e.2)
    have s : G.d M a ≤ 13 := by
      apply Nat.le_of_not_lt
      intro n
      have b := Nat.mul_le_mul (show 14 ≤ G.d M a by omega) (show 14 ≤ G.d M a by omega)
      omega
    have z := G.divide M a
    obtain ⟨x,hx⟩ := w.pick (p:=G.out M a) (by omega)
    have b := w.drop (G.out M a) hx
    obtain ⟨y,hy,n⟩ := w.pick (p:=fun y => G.out M a y ∧ y≠x) (by omega)
    have ax : f x=g x := byContradiction hx.2
    have ay : f y=g y := byContradiction hy.2
    have l := H.unique (show f y≠f x from fun e => n (i.inj e))
      (H.sym ((i.edge a y).mp hy.1)) (H.sym ((i.edge a x).mp hx.1))
      (b:=g a) (by rw [ay];exact H.sym ((j.edge a y).mp hy.1))
      (by rw [ax];exact H.sym ((j.edge a x).mp hx.1))
    exact False.elim (t l)
  · funext x; exact byContradiction (fun n => p ⟨x,n⟩)

theorem reconstruction (ag : G.Agree H T) (small : w.card T ≤ 111) :
    ∃ f, G.Iso H f ∧ Fix T f ∧ ∀ g, G.Iso H g → Fix T g → f=g := by
  obtain ⟨f,i,r⟩ := extend ag small
  exact ⟨f,i,r,fun g j s => uniqueIso i j T (by omega) (fun x a => (r x a).trans (s x a).symm)⟩


theorem sharp {x y : V} (edge : G.A x y) :
    ∃ (K : Moore w) (D : V → Prop), w.card D=112 ∧ ¬D x ∧ ¬D y ∧
      G.Agree K D ∧ G.Iso K (sw x y) ∧ ¬∃ f, G.Iso K f ∧ Fix D f := by
  let S := fun z => G.A x z ∨ G.A y z
  let D := fun z => (S z ∧ z≠x) ∧ z≠y
  let K := G.renamed x y
  have e := G.ne edge
  have n : w.card S = 114 := by
    have h : w.card S = w.card (G.A x)+w.card (G.A y) := by
      unfold Space.card
      rw [←w.add]
      apply congrArg w.tot
      funext z
      by_cases b : G.A x z
      · have k := G.tri edge b
        simp [S,bit,b,k]
      · simp [S,bit,b]
    rw [h,G.deg,G.deg]
  have a : S x := Or.inr (G.sym edge)
  have b : S y := Or.inl edge
  have z : w.card D=112 := by
    have j := w.drop S a
    have h := w.drop (fun t => S t ∧ t≠x) (x:=y) ⟨b,Ne.symm e⟩
    change w.card D + 1 = w.card (fun t => S t ∧ t≠x) at h
    omega
  have fix : ∀ t, ¬S t → sw x y t=t := by
    intro t nt
    simp [sw,show t≠x from fun i => nt (i.symm ▸ a),show t≠y from fun i => nt (i.symm ▸ b)]
  have same : ∀ t, ¬D t → t=x ∨ t=y ∨ ¬S t := by
    intro t nt
    by_cases g : t=x
    · exact .inl g
    by_cases h : t=y
    · exact .inr (.inl h)
    exact .inr (.inr (fun f => nt ⟨⟨f,g⟩,h⟩))
  have ag : G.Agree K D := by
    intro u v hu hv
    change G.A u v ↔ G.A (sw x y u) (sw x y v)
    rcases same u hu with rfl|rfl|g <;> rcases same v hv with rfl|rfl|h
    · rw [swSelf];exact iff_of_false G.loop G.loop
    · rw [swSelf,swOther];exact ⟨G.sym,G.sym⟩
    · rw [swSelf,fix _ h];exact iff_of_false (fun m => h (.inl m)) (fun m => h (.inr m))
    · rw [swOther,swSelf];exact ⟨G.sym,G.sym⟩
    · rw [swOther];exact iff_of_false G.loop G.loop
    · rw [swOther,fix _ h];exact iff_of_false (fun m => h (.inr m)) (fun m => h (.inl m))
    · rw [fix _ g,swSelf];exact iff_of_false (fun m => g (.inl (G.sym m))) (fun m => g (.inr (G.sym m)))
    · rw [fix _ g,swOther];exact iff_of_false (fun m => g (.inr (G.sym m))) (fun m => g (.inl (G.sym m)))
    · rw [fix _ g,fix _ h]
  have iso : G.Iso K (sw x y) := by
    refine ⟨fun p => injSw p,fun t => ⟨sw x y t, twiceSw x y t⟩,?_⟩
    intro u v
    change G.A u v ↔ G.A (sw x y (sw x y u)) (sw x y (sw x y v))
    rw [twiceSw,twiceSw]
  have dx : ¬D x := fun t => t.1.2 rfl
  refine ⟨K,D,z,dx,fun t => t.2 rfl,ag,iso,?_⟩
  rintro ⟨f,i,h⟩
  have t := uniqueIso i iso S (by omega) (fun u k => (h u (fun d => k d.1.1)).trans (fix u k).symm)
  have r := h x dx
  rw [t,swSelf] at r
  exact e r.symm


def Stable (G H : Moore w) (S : V → Prop) :=
  ∀ z, ¬S z → ∀ x, G.A x z ↔ H.A x z

variable {S : V → Prop}
theorem equalRows (s : G.Stable H S) (x : V) : G.d S x = H.d S x := by
  have p : G.out S x=H.out S x := by
    funext z
    exact propext ⟨fun a => ⟨(s z a.2 x).mp a.1,a.2⟩,fun a => ⟨(s z a.2 x).mpr a.1,a.2⟩⟩
  have l := G.divide S x
  have r := H.divide S x
  rw [p] at l;omega

-- Each unchanged neighbour of x needs a different new neighbour of y.
theorem change (s : G.Stable H S) {x y : V} (e : G.A x y) (b : ¬H.A x y) :
    57 ≤ G.d S x + G.d S y := by
  have a : S x := by
    apply byContradiction
    intro h
    exact b (H.sym ((s x h y).mp (G.sym e)))
  have c : S y := by
    apply byContradiction
    intro h
    exact b ((s y h x).mp e)
  let q := fun z t => H.row S y t ∧ H.A z t
  have l : 1 * w.card (G.out S x) ≤ w.tot (fun z => bit (G.out S x z)*w.card (q z)) := by
    apply w.lower
    intro z g
    have n : y≠z := fun f => g.2 (f ▸ c)
    obtain ⟨t,p,r⟩ := H.meet n (fun h => G.tri e g.1 ((s z g.2 y).mpr h))
    have u : S t := by
      apply byContradiction
      intro h
      have eq := G.unique n (G.sym e) (G.sym g.1) ((s t h y).mpr p) ((s t h z).mpr r)
      exact h (eq ▸ a)
    exact w.one (a:=t) ⟨⟨p,u⟩,r⟩
  have p := w.pack (p:=G.out S x) (q:=q) (s:=H.row S y)
    (fun _ _ _ k => k.1) (by
      intro z r t j k m o
      have n : x≠t := fun f => b (f.symm ▸ H.sym m.1.1)
      exact H.unique n ((s z j.2 x).mp j.1) (H.sym m.2) ((s r k.2 x).mp k.1) (H.sym o.2))
  have t : w.card (G.out S x) ≤ H.d S y := by rw [Nat.one_mul] at l;exact Nat.le_trans l p
  rw [←equalRows s] at t
  have v := G.divide S x
  omega

theorem coverChange (s : G.Stable H S) :
    G.Agree H (fun x => 29 ≤ G.d S x) := by
  intro x y a b
  have r : H.Stable G S := fun z h v => (s z h v).symm
  constructor
  · intro e
    apply byContradiction
    intro h
    have v := change s e h;omega
  · intro e
    apply byContradiction
    intro h
    have v := change r e h
    rw [←equalRows s,←equalRows s] at v;omega

theorem subsetSize {p : V → Prop} (k : Nat) (a : k≤w.card p) :
    ∃ q, w.card q=k ∧ ∀ x, q x → p x := by
  suffices ∀ n, ∀ r, w.card r≤n → k≤w.card r → ∃ q, w.card q=k ∧ ∀ x, q x → r x from
    this _ p (Nat.le_refl _) a
  intro n
  induction n with
  | zero => intro r l h;exact ⟨r,by omega,fun _ e => e⟩
  | succ n ih =>
    intro r l h
    by_cases e : w.card r=k
    · exact ⟨r,e,fun _ t => t⟩
    obtain ⟨x,t⟩ := w.pick (p:=r) (by omega)
    have b := w.drop r t
    obtain ⟨q,u,v⟩ := ih (fun y => r y ∧ y≠x) (by omega) (by omega)
    exact ⟨q,u,fun y m => (v y m).1⟩

theorem exchange (G : Moore w) (D : V → Prop) (f : V → Nat) :
    w.tot (fun x => G.d D x * f x) =
    w.tot (fun y => bit (D y)* w.tot (fun x => bit (G.A y x)*f x)) := by
  let g := fun x y => f x*bit (G.row D x y)
  have h : (fun x => G.d D x*f x) = (fun x => w.tot (g x)) := by
    funext x; rw [Nat.mul_comm];exact (w.times _ _).symm
  rw [h,w.flip g]
  apply congrArg w.tot
  funext y
  rw [←w.times]
  apply congrArg w.tot
  funext x
  have a : G.A x y ↔ G.A y x := ⟨G.sym,G.sym⟩
  by_cases i : D y <;> by_cases j : G.A y x <;> simp [g,row,bit,i,a,j]

theorem firstMoment (G : Moore w) (D : V → Prop) : w.tot (G.d D)=57*w.card D := by
  have e := G.exchange D (fun _ => 1)
  simp only [Nat.mul_one] at e
  rw [e]
  unfold Space.card
  rw [←w.times]
  apply congrArg w.tot
  funext y
  rw [Nat.mul_comm]
  exact congrArg (fun t => t*bit (D y)) (G.deg y)

theorem secondMoment (G : Moore w) (D : V → Prop) :
    w.tot (fun x => G.d D x*G.d D x) ≤ (w.card D+56)*w.card D := by
  rw [G.exchange D (G.d D)]
  change _ ≤ (w.card D+56)*w.tot (fun y => bit (D y))
  rw [←w.times]
  apply w.mono
  intro y
  change bit (D y) * G.cost D (G.A y) ≤ _
  by_cases h : D y
  · have t := G.budget h
    have z : G.cost D (G.row D y)+G.cost D (G.out D y)=G.cost D (G.A y) :=
      G.splitCost D (G.A y) D
    rw [yes h,Nat.one_mul,Nat.mul_one]
    omega
  · simp [no h]

theorem cross (G : Moore w) (D S : V → Prop) :
    w.tot (fun x => bit (S x)*G.d D x) = G.cost S D := by
  have h := G.exchange D (fun x => bit (S x))
  simp only [Nat.mul_comm (G.d D _) (bit _)] at h
  rw [h]
  unfold cost
  apply congrArg w.tot
  funext y
  apply congrArg (fun t => bit (D y)*t)
  apply congrArg w.tot
  funext x
  by_cases a : G.A y x <;> by_cases b : S x <;> simp [row,bit,a,b]

theorem integerLine (a x : Nat) : (2*a+1)*x ≤ x*x+a*(a+1) := by
  rcases Nat.lt_or_ge a x with p | p
  · have h := Nat.mul_le_mul_right (x-a) (show a+1≤x by omega)
    have hx := Nat.mul_le_mul_left x (show a ≤ x by omega)
    rw [Nat.mul_comm x a] at hx
    rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul,Nat.add_mul,Nat.mul_comm x a] at h
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  · have h := Nat.mul_le_mul_right (a+1-x) p
    have hx := Nat.mul_le_mul_left a (show x ≤ a+1 by omega)
    rw [Nat.mul_add] at hx
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_add,Nat.mul_comm x a,Nat.mul_add] at h
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega

theorem density (p : Prop) (m : Nat) :
    3*m+6*(bit p*m) ≤ m*m+2+18*bit p := by
  by_cases h : p
  · have z := integerLine 4 m
    rw [yes h,Nat.one_mul];omega
  · have z := integerLine 1 m
    rw [no h,Nat.zero_mul];omega

def Order3250 (w : Space V) := w.tot (fun _ => 1) = 3250

theorem mass (G : Moore w) (ord : Order3250 w) {D S : V → Prop}
    (k : w.card D=112) (hi : ∀ y, D y → 29 ≤ G.d S y) : 741 ≤ w.card S := by
  have cost := G.price hi
  have sec := G.secondMoment D
  have l := w.mono (f:=fun x => 3*G.d D x+6*(bit (S x)*G.d D x))
    (g:=fun x => G.d D x*G.d D x+2*1+18*bit (S x)) (fun x => density _ _)
  rw [w.add,w.times,w.times,G.firstMoment,G.cross,w.add,w.add] at l
  have c : w.tot (fun _ => 2*1) = 2*3250 := (w.times 2 (fun _ => 1)).trans (congrArg (2*·) ord)
  have p : w.tot (fun x => 18*bit (S x)) = 18*w.card S := w.times 18 _
  rw [c,p] at l
  rw [k] at sec cost l
  omega

theorem distance (ord : Order3250 w) (s : G.Stable H S) (n : w.card S ≤ 740) :
    ∃ (D : V → Prop) (f : V → V), w.card D ≤ 111 ∧ G.Iso H f ∧ Fix D f ∧ Fix S f := by
  let T := fun x => 29 ≤ G.d S x
  have h : w.card T ≤ 111 := by
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨D,k,u⟩ := subsetSize (p:=T) 112 bad
    have t := G.mass ord k (S:=S) u
    omega
  let L := fun x => T x ∧ S x
  have cut : w.card L ≤ w.card T := w.sub (fun _ a => a.1)
  have ag : G.Agree H L := by
    intro x y nx ny
    by_cases a : S x
    · by_cases b : S y
      · exact coverChange s x y (fun p => nx ⟨p,a⟩) (fun p => ny ⟨p,b⟩)
      · exact s y b x
    · exact ⟨fun u => H.sym ((s x a y).mp (G.sym u)),fun u => G.sym ((s x a y).mpr (H.sym u))⟩
  obtain ⟨f,i,a⟩ := extend ag (Nat.le_trans cut h)
  exact ⟨L,f,Nat.le_trans cut h,i,a,fun x u => a x (fun z => u z.2)⟩

-- A ten-vertex model, with outer pentagon, inner star and spokes.
def arc (i j : Fin 10) :=
  (i.val<5 ∧ j.val=(i.val+1)%5) ∨ (i.val<5 ∧ j.val=i.val+5) ∨
  (5≤i.val ∧ j.val=5+(i.val+2)%5)
def pet (i j : Fin 10) := arc i j ∨ arc j i
def region (G : Moore w) (o : V) (B : V → Prop) (x : V) :=
  x=o ∨ B x ∨ ∃ u, B u ∧ G.A u x
def occurs (G : Moore w) (o : V) (B : V → Prop) :=
  ∃ a : Fin 10 → V, (∀ i j, a i=a j → i=j) ∧ (∀ i, G.region o B (a i)) ∧
    (∀ i j, pet i j ↔ G.A (a i) (a j))

theorem moveCopy {o : V} {B : V → Prop} {f : V → V}
    (iso : G.Iso H f) (c : f o=o) (par : ∀ x, B x → f x=x)
    (p : G.occurs o B) : H.occurs o B := by
  obtain ⟨a,i,r,e⟩ := p
  refine ⟨fun j => f (a j),fun j k h => i j k (iso.inj h),?_,fun j k => (e j k).trans (iso.edge _ _)⟩
  intro j
  change H.region o B (f (a j))
  rcases r j with t|t|⟨x,b,g⟩
  · exact Or.inl ((congrArg f t).trans c)
  · exact Or.inr (Or.inl ((par _ t).symm ▸ t))
  · have h := (iso.edge _ _).mp g
    rw [par x b] at h
    exact Or.inr (Or.inr ⟨x,b,h⟩)

theorem localSeparation (ord : Order3250 w) (s : G.Stable H S)
    {o : V} {B : V → Prop} (no : ¬S o) (safe : ∀ x, B x → ¬S x)
    (p : G.occurs o B) (absent : ¬H.occurs o B) : 741 ≤ w.card S := by
  apply Nat.le_of_not_lt
  intro n
  obtain ⟨_,f,_,i,_,a⟩ := distance ord s (by omega)
  exact absent (moveCopy i (a o no) (fun x t => a x (safe x t)) p)

theorem outsideCount (ord : Order3250 w) (s : G.Stable H S)
    {o : V} {B : V → Prop} (no : ¬S o) (safe : ∀ x, B x → ¬S x)
    (p : G.occurs o B) (absent : ¬H.occurs o B)
    (k : Nat) (cap : w.card (fun x => S x ∧ G.region o B x) ≤ 56*k) :
    741 ≤ 56*k + w.card (fun x => S x ∧ ¬G.region o B x) := by
  have t := localSeparation ord s no safe p absent
  have l := w.part S (G.region o B)
  omega

theorem exteriorDensity (p : Prop) (m : Nat) :
    3*m+8*(bit p*m) ≤ m*m+2+28*bit p := by
  by_cases h : p
  · have z := integerLine 5 m
    rw [yes h,Nat.one_mul];omega
  · have z := integerLine 1 m
    rw [no h,Nat.zero_mul];omega

theorem exteriorMass (G : Moore w) (ord : Order3250 w) {D E : V → Prop}
    (k : w.card D=112) (r : Nat) (hi : ∀ y, D y → r ≤ G.d E y) :
    896*r ≤ 6164+28*w.card E := by
  have cost := G.price hi
  have sec := G.secondMoment D
  have l := w.mono (f:=fun x => 3*G.d D x+8*(bit (E x)*G.d D x))
    (g:=fun x => G.d D x*G.d D x+2*1+28*bit (E x)) (fun x => exteriorDensity _ _)
  rw [w.add,w.times,w.times,G.firstMoment,G.cross,w.add,w.add] at l
  have c : w.tot (fun _ => 2*1) = 2*3250 := (w.times 2 (fun _ => 1)).trans (congrArg (2*·) ord)
  have p : w.tot (fun x => 28*bit (E x)) = 28*w.card E := w.times 28 _
  rw [c,p] at l
  rw [k] at sec cost l
  omega

theorem overlapInside (G : Moore w) {o x : V} {B : V → Prop}
    (nr : ¬S o) (safe : ∀ u, B u → ¬S u) (sx : S x) :
    G.d (fun y => S y ∧ G.region o B y) x ≤ w.card B := by
  let I := G.row (fun y => S y ∧ G.region o B y) x
  let q := fun y u => B u ∧ G.A u y
  have l : 1*w.card I ≤ w.tot (fun y => bit (I y)*w.card (q y)) := by
    apply w.lower
    intro y h
    have p := h.2.1
    rcases h.2.2 with a|b|⟨z,c,d⟩
    · exact False.elim (nr (a ▸ p))
    · exact False.elim (safe y b p)
    · exact w.one (a:=z) ⟨c,d⟩
  rw [Nat.one_mul] at l
  exact Nat.le_trans l (w.pack (p:=I) (q:=q) (s:=B) (fun _ _ _ k => k.1)
    (fun a b u i j g h => G.unique (show x≠u from fun e => safe u g.1 (e ▸ sx))
      i.1 g.2 j.1 h.2))

theorem exterior (ord : Order3250 w) (s : G.Stable H S)
    {o : V} {B : V → Prop} (nr : ¬S o) (safe : ∀ u, B u → ¬S u)
    (p : G.occurs o B) (absent : ¬H.occurs o B) :
    896*(29-w.card B) ≤ 6164 + 28*w.card (fun y => S y ∧ ¬G.region o B y) := by
  let L := fun x => 29 ≤ G.d S x ∧ S x
  have count : 112 ≤ w.card L := by
    apply Nat.le_of_not_lt
    intro n
    have ag : G.Agree H L := by
      intro x y nx ny
      by_cases a : S x
      · by_cases b : S y
        · exact coverChange s x y (fun q => nx ⟨q,a⟩) (fun q => ny ⟨q,b⟩)
        · exact s y b x
      · exact ⟨fun u => H.sym ((s x a y).mp (G.sym u)),fun u => G.sym ((s x a y).mpr (H.sym u))⟩
    obtain ⟨f,i,h⟩ := extend ag (by omega)
    exact absent (moveCopy i (h o (fun e => nr e.2)) (fun x t => h x (fun e => safe x t e.2)) p)
  obtain ⟨D,k,sub⟩ := subsetSize 112 count
  apply G.exteriorMass ord k
  intro x a
  obtain ⟨b,c⟩ := sub x a
  have e := G.overlapInside nr safe c
  have l : G.d (fun y => S y ∧ G.region o B y) x +
      G.d (fun y => S y ∧ ¬G.region o B y) x = G.d S x := by
    have u := w.part (G.row S x) (G.region o B)
    unfold d row at *
    simpa only [and_assoc] using u
  omega

theorem twelve {n : Nat} (h : 896*(29-12) ≤ 6164+28*n) : 324 ≤ n := by omega
theorem eleven {n : Nat} (h : 896*(29-11) ≤ 6164+28*n) : 356 ≤ n := by omega

theorem linearExterior {k n : Nat} (h : 896*(29-k) ≤ 6164+28*n) : 708 ≤ 32*k+n := by omega

-- Count changed branches by excluding the branch of a high vertex.
theorem branchSpread (s : G.Stable H S)
    {o : V} {B C : V → Prop} (nr : ¬S o)
    (p : G.occurs o B) (absent : ¬H.occurs o B)
    (parents : ∀ x, C x → ¬S x)
    (belongs : ∀ x, S x → ∃ u, C u ∧ G.A u x) :
    30 ≤ w.card C := by
  obtain ⟨x,sx,hi⟩ : ∃ x, S x ∧ 29 ≤ G.d S x := by
    apply byContradiction
    intro h
    have a : G.Agree H (fun _ => False) := by
      intro u v _ _
      by_cases l : S u
      · by_cases r : S v
        · exact coverChange s u v (fun t => h ⟨u,l,t⟩) (fun t => h ⟨v,r,t⟩)
        · exact s v r u
      · exact ⟨fun t => H.sym ((s u l v).mp (G.sym t)),fun t => G.sym ((s u l v).mpr (H.sym t))⟩
    have i : G.Iso H id := ⟨fun k => k,fun y => ⟨y,rfl⟩,fun u v => a u v id id⟩
    exact absent (moveCopy i rfl (fun _ _ => rfl) p)
  obtain ⟨z,t,h⟩ := belongs x sx
  let D := fun u => C u ∧ u≠z
  have d : w.card D+1=w.card C := w.drop C t
  have j := G.overlapInside (B:=D) nr (fun u f => parents u f.1) sx
  have m : G.d S x ≤ G.d (fun y => S y ∧ G.region o D y) x := by
    apply w.sub
    intro y b
    obtain ⟨u,g,k⟩ := belongs y b.2
    have n : u≠z := fun e => G.tri h (e ▸ k) b.1
    exact ⟨b.1,b.2,.inr (.inr ⟨u,⟨g,n⟩,k⟩)⟩
  omega

end Moore
end
end S871

#print axioms S871.yes
#print axioms S871.no
#print axioms S871.bitMax
#print axioms S871.bitLe
#print axioms S871.Space.mono
#print axioms S871.Space.add
#print axioms S871.Space.times
#print axioms S871.Space.zero
#print axioms S871.Space.flip
#print axioms S871.Space.single
#print axioms S871.Space.sub
#print axioms S871.Space.part
#print axioms S871.Space.one
#print axioms S871.Space.pick
#print axioms S871.Space.drop
#print axioms S871.Space.only
#print axioms S871.Space.sameSize
#print axioms S871.Space.minimum
#print axioms S871.Space.pack
#print axioms S871.Space.lower
#print axioms S871.Moore.divide
#print axioms S871.Moore.ne
#print axioms S871.Moore.low
#print axioms S871.Moore.nb
#print axioms S871.Moore.sole
#print axioms S871.Moore.price
#print axioms S871.Moore.splitCost
#print axioms S871.Moore.budget
#print axioms S871.Moore.transfer
#print axioms S871.Moore.pair
#print axioms S871.Moore.cheapCore
#print axioms S871.Moore.missing
#print axioms S871.Moore.twice
#print axioms S871.Moore.rich
#print axioms S871.Moore.longLine
#print axioms S871.Moore.lineCost
#print axioms S871.Moore.boundary
#print axioms S871.Moore.commonCap
#print axioms S871.Moore.gap
#print axioms S871.Moore.twoHubs
#print axioms S871.Moore.makeRigid
#print axioms S871.Moore.Rigid.next
#print axioms S871.Moore.Rigid.heavy
#print axioms S871.Moore.Rigid.apart
#print axioms S871.Moore.Rigid.impossible
#print axioms S871.Moore.extendOne
#print axioms S871.Moore.swSelf
#print axioms S871.Moore.swOther
#print axioms S871.Moore.twiceSw
#print axioms S871.Moore.injSw
#print axioms S871.Moore.cardSw
#print axioms S871.Moore.extend
#print axioms S871.Moore.uniqueIso
#print axioms S871.Moore.reconstruction
#print axioms S871.Moore.sharp
#print axioms S871.Moore.equalRows
#print axioms S871.Moore.change
#print axioms S871.Moore.coverChange
#print axioms S871.Moore.subsetSize
#print axioms S871.Moore.exchange
#print axioms S871.Moore.firstMoment
#print axioms S871.Moore.secondMoment
#print axioms S871.Moore.cross
#print axioms S871.Moore.integerLine
#print axioms S871.Moore.density
#print axioms S871.Moore.mass
#print axioms S871.Moore.distance
#print axioms S871.Moore.moveCopy
#print axioms S871.Moore.localSeparation
#print axioms S871.Moore.outsideCount
#print axioms S871.Moore.exteriorDensity
#print axioms S871.Moore.exteriorMass
#print axioms S871.Moore.overlapInside
#print axioms S871.Moore.exterior
#print axioms S871.Moore.twelve
#print axioms S871.Moore.eleven
#print axioms S871.Moore.linearExterior
#print axioms S871.Moore.branchSpread

import Std
set_option maxHeartbeats 6000000
namespace S904

-- All sign bits are represented by natural numbers modulo two.
namespace Sign
def tri (a b c : Nat) := (a+b+c)%2
theorem switch (a b c x y z : Nat) :
    tri ((a+x+y)%2) ((b+y+z)%2) ((c+z+x)%2) = tri a b c := by
  unfold tri; omega

def add (xs : List Nat) := xs.sum
theorem repeated (l : List Nat) (a : Nat) :
    (l.map (fun x => a+x)).sum = l.length*a+l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.length_cons,List.sum_cons,ih,Nat.succ_mul]
    omega

theorem parityMap (l : List Nat) : (l.map (fun x => x%2)).sum%2 = l.sum%2 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

-- A list entry is the sum of the two other edge bits at each third branch.
theorem pair (l : List Nat) (a x y : Nat) (n : l.length=55)
    (degrees : l.sum+2*a=x+y) :
    (l.map (fun t => (a+t)%2)).sum%2 = (a+x+y)%2 := by
  have t := parityMap (l.map (fun z => a+z))
  rw [repeated,n] at t
  simp only [List.map_map,Function.comp_def] at t
  omega

-- Arc reversal is a product of 1540 swaps. Row advance followed by the
-- turn at the arrival label is the same reversal in row coordinates.
theorem rowParity (adv turns : Nat) (fact : (adv+turns)%2=(56*55/2)%2) :
    adv%2=turns%2 := by omega

theorem recover (a b c x y z s t u : Nat)
    (ab : s%2=(a+x+y)%2) (bc : t%2=(b+y+z)%2)
    (ca : u%2=(c+z+x)%2) : tri s t u=tri a b c := by
  unfold tri; omega

theorem spanning (cycles sign : Nat) (n : cycles=1) (eq : sign=(56-cycles)%2) :
    sign=1 := by omega

theorem minimumTurn (f d r bits : Nat) (noFix : f=0) (size : f+2*d+r=55)
    (types : r=0 ∨ 3≤r) (par : r=3 → bits=d%2) (min : r≤3) :
    r=3 ∧ d=26 ∧ bits=0 := by omega

theorem longTax (f d r bits : Nat) (size : f+2*d+r=55)
    (types : r=0 ∨ 3≤r) (par : r=3 → bits=d%2) (bit : bits≤1) :
    3≤r+3*f ∧ 3+2*bits≤r+5*f := by omega

theorem wedge (d : Nat) (even : d%2=0) : d≤d*(d-1) := by
  by_cases h : d=0
  · omega
  have a : 1≤d-1 := by omega
  simpa using Nat.mul_le_mul_left d a

theorem density (pairs b t1 t2 t3 odd : Nat)
    (degrees : b≤t2+3*t3)
    (count : 55*b=t1+2*t2+3*t3) (oddCount : odd=t1+t3)
    (occupied : b≤pairs) : 3*odd≤163*pairs := by omega

theorem fiveRoots (marked pentOdd oddTriples singles : Nat)
    (inc : marked≤5*pentOdd) (dens : 3*oddTriples≤163*marked)
    (one : singles≤oddTriples) : 3*singles≤815*pentOdd := by omega
end Sign

-- Agreement capacity for a colour with a occurrences in r runs.
namespace Colour
theorem budget (h a r hits : Nat) (cap : a≤h) (pos : 1≤r)
    (once : r=1 → hits=0) (twice : r=2 → 2*hits≤a) (all : hits≤a) :
    2*hits+a≤r*h ∧ 2*hits≤(r-1)*h := by
  by_cases u : r=1
  · subst r; simp; omega
  by_cases t : r=2
  · subst r; simp; omega
  have b : 3*h≤r*h := Nat.mul_le_mul_right h (by omega)
  have c : 2*h≤(r-1)*h := Nat.mul_le_mul_right h (by omega)
  omega

structure Group (h : Nat) where
  a : Nat
  r : Nat
  m : Nat
  cap : a≤h
  pos : 1≤r
  once : r=1 → m=0
  twice : r=2 → 2*m≤a
  all : m≤a

theorem totals {h : Nat} (xs : List (Group h)) :
    2*(xs.map Group.m).sum+(xs.map Group.a).sum ≤ (xs.map Group.r).sum*h ∧
    (xs.map Group.a).sum≤xs.length*h ∧
    2*(xs.map Group.m).sum+xs.length*h≤(xs.map Group.r).sum*h ∧
    xs.length≤(xs.map Group.r).sum := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    have t := budget _ _ _ _ x.cap x.pos x.once x.twice x.all
    have p := x.pos
    have c := x.cap
    have e : (x.r-1)*h+h=x.r*h := by
      conv => rhs; rw [← Nat.sub_add_cancel p,Nat.succ_mul]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul]
    omega

theorem uniqueRepeat (k h r m d : Nat)
    (bound : 3*k≤d*h) (paid : 2*m+d*h≤r*h)
    (present : 0<m) (low : r*h<3*k+2*h) :
    d+1=r ∧ 2*m≤h := by
  have t : d<r := by
    apply Classical.byContradiction; intro a
    have := Nat.mul_le_mul_right h (Nat.le_of_not_lt a)
    omega
  have u : r<d+2 := by
    apply Classical.byContradiction; intro a
    have z := Nat.mul_le_mul_right h (Nat.le_of_not_lt a)
    rw [Nat.add_mul] at z
    omega
  have : r=d+1 := by omega
  subst r; rw [Nat.add_mul d 1 h,Nat.one_mul] at paid
  omega

-- If there is just one repeated pair, it uses two different sides.
theorem shortPair (k h x y m : Nat) (cap : x+y≤h)
    (hit : m≤x ∧ m≤y) (one : k≤x+2*h) :
    m+k≤3*h ∧ (k≤y+2*h → 2*k≤5*h) := by omega

theorem twoSmall (a b c : Nat) (min : 3≤a ∧ 3≤b ∧ 3≤c)
    (len : a+b+c≤10) : (a=3 ∨ b=3) ∧ (a=3 ∨ c=3) ∧ (b=3 ∨ c=3) := by omega

theorem constantSide (k h ell m : Nat) (cap : k≤h) (size : k≤56)
    (touch : m≤2*(h-k)+k) (few : ell≤3 → m≤2*(h-k)) :
    9*k+m≤9*h+15*ell ∧ (k≤7 → 0<ell → 9*k+9+m≤9*h+15*ell) := by omega
end Colour

-- A track supplies its counts. M=9 on a period-three lap and zero otherwise.
def mark (k : Nat) : Nat := if k=3 then 9 else 0
structure Lap where
  k : Nat
  h : Nat
  l : Nat
  m : Nat
  size : 3≤k ∧ k≤56
  maxPairs : m≤3*k
  constOr :
    (9*k+m≤9*h+15*l ∧ (k≤7 → 0<l → 9*k+9+m≤9*h+15*l)) ∨
    (6≤l ∧ (∀ j : Nat, 2≤j → l<3*(j+1) → k≤j*h) ∧
     2*m+3*k≤l*h ∧ (0<m → 3*k+h≤l*h) ∧
     (0<m → l*h<3*k+2*h →
       2*m≤h ∧ (l≤10 → m+k≤3*h) ∧ (l=9 → 2*k≤5*h)))

def cost (x : Lap) := 9*x.h+15*x.l+mark x.k-x.m

def Estimates (k h l m c : Nat) : Prop :=
  (k≤28 → 7*k≤c) ∧ (29≤k → k≤48 → 5*k+39≤c) ∧
  5*k+16≤c ∧ (8≤k → k≤53 → 5*k+32≤c) ∧
  (k≤7 → 9*k+mark k≤c ∧ (c<9*k+mark k+9 → l=0)) ∧
  (49≤k → 288≤c) ∧ (52≤k → 297≤c) ∧ (k=56 → 306≤c) ∧
  (51=k → c<297 → h=17 ∧ l=9 ∧ m=0) ∧
  (52=k → c<306 → (h=18 ∧ l=9 ∧ m=0) ∨ (h=13 ∧ l=12 ∧ m=0)) ∧
  (53=k → c<306 → h=18 ∧ l=9 ∧ m=0) ∧
  (l=0 → 9*k≤c) ∧ m≤9*h+15*l+mark k

theorem bigChanges (k h l m : Nat) (size : k≤56)
    (many : 18≤l) (cap : m≤3*k) (pairs : 2*m+3*k≤l*h) :
    312+m≤9*h+15*l ∨ (k≤28 ∧ 270+m≤9*h+15*l) := by
  by_cases t : h≤30
  · have a := Nat.mul_le_mul_left (l-18) t
    have b : (l-18)*h+18*h=l*h := by rw [← Nat.add_mul,Nat.sub_add_cancel many]
    omega
  · omega

-- Cases on the number of changes.
theorem case6 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤2*h) (pay : 2*m+3*k≤6*h) (_rep : 0<m → 3*k+h≤6*h)
    (_single : 0<m → 6*h<3*k+2*h →
       2*m≤h ∧ (6≤10 → m+k≤3*h) ∧ (6=9 → 2*k≤5*h)) :
    Estimates k h 6 m (9*h+15*6+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case7 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤2*h) (pay : 2*m+3*k≤7*h) (_rep : 0<m → 3*k+h≤7*h)
    (_single : 0<m → 7*h<3*k+2*h →
       2*m≤h ∧ (7≤10 → m+k≤3*h) ∧ (7=9 → 2*k≤5*h)) :
    Estimates k h 7 m (9*h+15*7+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case8 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤2*h) (pay : 2*m+3*k≤8*h) (_rep : 0<m → 3*k+h≤8*h)
    (_single : 0<m → 8*h<3*k+2*h →
       2*m≤h ∧ (8≤10 → m+k≤3*h) ∧ (8=9 → 2*k≤5*h)) :
    Estimates k h 8 m (9*h+15*8+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case9 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤3*h) (pay : 2*m+3*k≤9*h) (_rep : 0<m → 3*k+h≤9*h)
    (_single : 0<m → 9*h<3*k+2*h →
       2*m≤h ∧ (9≤10 → m+k≤3*h) ∧ (9=9 → 2*k≤5*h)) :
    Estimates k h 9 m (9*h+15*9+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case10 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤3*h) (pay : 2*m+3*k≤10*h) (_rep : 0<m → 3*k+h≤10*h)
    (_single : 0<m → 10*h<3*k+2*h →
       2*m≤h ∧ (10≤10 → m+k≤3*h) ∧ (10=9 → 2*k≤5*h)) :
    Estimates k h 10 m (9*h+15*10+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case11 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤3*h) (pay : 2*m+3*k≤11*h) (_rep : 0<m → 3*k+h≤11*h)
    (_single : 0<m → 11*h<3*k+2*h →
       2*m≤h ∧ (11≤10 → m+k≤3*h) ∧ (11=9 → 2*k≤5*h)) :
    Estimates k h 11 m (9*h+15*11+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case12 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤4*h) (pay : 2*m+3*k≤12*h) (_rep : 0<m → 3*k+h≤12*h)
    (_single : 0<m → 12*h<3*k+2*h →
       2*m≤h ∧ (12≤10 → m+k≤3*h) ∧ (12=9 → 2*k≤5*h)) :
    Estimates k h 12 m (9*h+15*12+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case13 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤4*h) (pay : 2*m+3*k≤13*h) (_rep : 0<m → 3*k+h≤13*h)
    (_single : 0<m → 13*h<3*k+2*h →
       2*m≤h ∧ (13≤10 → m+k≤3*h) ∧ (13=9 → 2*k≤5*h)) :
    Estimates k h 13 m (9*h+15*13+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case14 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤4*h) (pay : 2*m+3*k≤14*h) (_rep : 0<m → 3*k+h≤14*h)
    (_single : 0<m → 14*h<3*k+2*h →
       2*m≤h ∧ (14≤10 → m+k≤3*h) ∧ (14=9 → 2*k≤5*h)) :
    Estimates k h 14 m (9*h+15*14+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case15 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤5*h) (pay : 2*m+3*k≤15*h) (_rep : 0<m → 3*k+h≤15*h)
    (_single : 0<m → 15*h<3*k+2*h →
       2*m≤h ∧ (15≤10 → m+k≤3*h) ∧ (15=9 → 2*k≤5*h)) :
    Estimates k h 15 m (9*h+15*15+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case16 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤5*h) (pay : 2*m+3*k≤16*h) (_rep : 0<m → 3*k+h≤16*h)
    (_single : 0<m → 16*h<3*k+2*h →
       2*m≤h ∧ (16≤10 → m+k≤3*h) ∧ (16=9 → 2*k≤5*h)) :
    Estimates k h 16 m (9*h+15*16+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem case17 (k h m : Nat) (sz : 3≤k ∧ k≤56) (lim : m≤3*k)
    (q : k≤5*h) (pay : 2*m+3*k≤17*h) (_rep : 0<m → 3*k+h≤17*h)
    (_single : 0<m → 17*h<3*k+2*h →
       2*m≤h ∧ (17≤10 → m+k≤3*h) ∧ (17=9 → 2*k≤5*h)) :
    Estimates k h 17 m (9*h+15*17+mark k-m) := by
  unfold Estimates mark
  split <;> omega

theorem estimates (x : Lap) : Estimates x.k x.h x.l x.m (cost x) := by
  obtain ⟨k,h,l,m,sz,lim,alt⟩ := x
  change Estimates k h l m (9*h+15*l+mark k-m)
  rcases alt with a|⟨many,wide,pay,rep,single⟩
  · unfold Estimates mark
    split <;> omega
  by_cases b : 18≤l
  · have := bigChanges k h l m sz.2 b lim pay
    unfold Estimates mark
    split <;> omega
  by_cases v6 : l=6
  · subst l; exact case6 k h m sz lim (wide 2 (by decide) (by decide)) pay rep single
  by_cases v7 : l=7
  · subst l; exact case7 k h m sz lim (wide 2 (by decide) (by decide)) pay rep single
  by_cases v8 : l=8
  · subst l; exact case8 k h m sz lim (wide 2 (by decide) (by decide)) pay rep single
  by_cases v9 : l=9
  · subst l; exact case9 k h m sz lim (wide 3 (by decide) (by decide)) pay rep single
  by_cases v10 : l=10
  · subst l; exact case10 k h m sz lim (wide 3 (by decide) (by decide)) pay rep single
  by_cases v11 : l=11
  · subst l; exact case11 k h m sz lim (wide 3 (by decide) (by decide)) pay rep single
  by_cases v12 : l=12
  · subst l; exact case12 k h m sz lim (wide 4 (by decide) (by decide)) pay rep single
  by_cases v13 : l=13
  · subst l; exact case13 k h m sz lim (wide 4 (by decide) (by decide)) pay rep single
  by_cases v14 : l=14
  · subst l; exact case14 k h m sz lim (wide 4 (by decide) (by decide)) pay rep single
  by_cases v15 : l=15
  · subst l; exact case15 k h m sz lim (wide 5 (by decide) (by decide)) pay rep single
  by_cases v16 : l=16
  · subst l; exact case16 k h m sz lim (wide 5 (by decide) (by decide)) pay rep single
  by_cases v17 : l=17
  · subst l; exact case17 k h m sz lim (wide 5 (by decide) (by decide)) pay rep single
  omega

def total {α} (xs : List α) (f : α → Nat) := (xs.map f).sum

-- The larger laps are listed first.
def rest (ys : List Lap) := total ys Lap.k
def bill (ys : List Lap) := total ys cost
theorem floorSum (ys : List Lap) :
    5*rest ys+16*ys.length≤bill ys ∧ 3*ys.length≤rest ys ∧
    ((∀ y ∈ ys, y.k≤28) → 7*rest ys≤bill ys) := by
  induction ys with
  | nil => simp [rest,bill,total]
  | cons y l ih =>
    have h := estimates y
    unfold Estimates at h
    have := y.size
    change 5*(y.k+rest l)+16*(l.length+1)≤cost y+bill l ∧
      3*(l.length+1)≤y.k+rest l ∧
      ((∀ z ∈ y::l, z.k≤28) → 7*(y.k+rest l)≤cost y+bill l)
    refine ⟨by omega,by omega,?_⟩
    intro w
    have := ih.2.2 (fun z hz => w z (by simp [hz]))
    have := w y (by simp)
    omega

theorem fCharge (xs : List Lap) (f : Nat) (pos : 1≤f) (sz : rest xs+2*f=56) :
    333≤bill xs+36*f := by
  have a := floorSum xs
  cases xs with
  | nil => simp [rest,total] at sz; omega
  | cons x l =>
    change x.k+rest l+2*f=56 at sz
    change 333≤cost x+bill l+36*f
    have := floorSum l
    have b := estimates x
    unfold Estimates at b
    cases l with
    | nil => simp [rest,bill,total] at *; omega
    | cons z t => simp only [List.length_cons] at *; omega

def normal (x : Lap) :=
  (x.k=51 ∧ x.h=17 ∧ x.l=9) ∨ (x.k=52 ∧ x.h=18 ∧ x.l=9) ∨
  (x.k=52 ∧ x.h=13 ∧ x.l=12) ∨ (x.k=53 ∧ x.h=18 ∧ x.l=9)


theorem min36 (x : Lap) : 36≤cost x := by
  have a := (estimates x).2.2.1
  have b := (estimates x).2.2.2.2.1
  have := x.size
  unfold mark at b
  split at b <;> omega

theorem splitTwo (x y : Lap) (ord : y.k≤x.k) (sz : x.k+y.k=56) :
    333≤cost x+cost y ∧
    (cost x+cost y<342 → normal x ∧ y.l=0) ∧
    (cost x+cost y<351 → 50≤x.k ∧ x.k≤53 ∧ 0<x.l) := by
  have s := y.size
  have w := min36 y
  by_cases low : cost x+cost y<351
  · have small : y.k≤6 := by
      by_cases small : x.k≤28
      · have := (estimates x).1 small
        have := (estimates y).1 (by omega)
        omega
      by_cases big : 8≤y.k
      · have := (estimates x).2.1 (by omega) (by omega)
        have := (estimates y).2.2.2.1 big (by omega)
        omega
      have := (estimates x).2.2.2.2.2.1 (by omega)
      have := ((estimates y).2.2.2.2.1 (by omega)).1
      omega
    have e := (estimates x).2.2.2.2.2.1 (by omega)
    have f := (estimates x).2.2.2.2.2.2.1
    have u := (estimates x).2.2.2.2.2.2.2.2.2.2.2.1
    have d := (estimates y).2.2.2.2.1 (by omega)
    have mid : x.k≥50 ∧ x.k≤53 ∧ 0<x.l := by omega
    refine ⟨by omega,?_,fun _ => mid⟩
    intro low2
    have yy : y.l=0 := by
      apply d.2
      unfold mark; split <;> omega
    refine ⟨?_,yy⟩
    unfold normal
    by_cases r : x.k=51
    · have := (estimates x).2.2.2.2.2.2.2.2.1 r.symm (by omega)
      exact Or.inl ⟨r, this.1,this.2.1⟩
    by_cases t : x.k=53
    · have := (estimates x).2.2.2.2.2.2.2.2.2.2.1 t.symm (by omega)
      exact Or.inr (Or.inr (Or.inr ⟨t,this.1,this.2.1⟩))
    have v : 52=x.k := by omega
    have := (estimates x).2.2.2.2.2.2.2.2.2.1 v (by omega)
    omega
  · omega

theorem more (x : Lap) (ys : List Lap) (ord : ∀ y ∈ ys, y.k≤x.k)
    (sz : x.k+rest ys=56) (many : 2≤ys.length) :
    351≤cost x+bill ys := by
  have a := floorSum ys
  by_cases q : x.k≤28
  · have := a.2.2 (by intro y hy; exact Nat.le_trans (ord y hy) q)
    have := (estimates x).1 q
    omega
  by_cases u : x.k≤48
  · have := (estimates x).2.1 (by omega) u
    omega
  have j : 72≤bill ys := by
    cases ys with
    | nil => simp at many
    | cons y l =>
      cases l with
      | nil => simp at many
      | cons z t =>
        have := min36 y
        have := min36 z
        change 72≤cost y+(cost z+bill t)
        omega
  have := (estimates x).2.2.2.2.2.1 (by omega)
  omega

theorem whole (x : Lap) (eq : x.k=56) : 306≤cost x := by
  have h := estimates x
  unfold Estimates at h; omega

theorem cancel (xs : List Lap) :
    bill xs+total xs Lap.m=9*total xs Lap.h+15*total xs Lap.l+
      total xs (fun x => mark x.k) := by
  induction xs with
  | nil => simp [bill,total]
  | cons x l ih =>
    have h := estimates x
    unfold Estimates at h
    simp only [bill,total,List.map_cons,List.sum_cons] at *
    unfold cost at *
    omega

namespace Isolation
-- At low cost every side of the large lap uses the indicated number of runs.
theorem profile (x : Lap) (a b c : Nat) (ok : normal x)
    (sum : a+b+c=x.l) (a1 : a≤2 → x.k≤2*x.h) (b1 : b≤2 → x.k≤2*x.h)
    (c1 : c≤2 → x.k≤2*x.h) (a2 : a≤3 → x.k≤3*x.h)
    (b2 : b≤3 → x.k≤3*x.h) (c2 : c≤3 → x.k≤3*x.h) :
    (a=3 ∧ b=3 ∧ c=3 ∧ x.k≥51 ∧ x.h≤18 ∧ x.k+2≥2*x.h+18) ∨
    (a=4 ∧ b=4 ∧ c=4 ∧ x.k=52 ∧ x.h=13) := by
  unfold normal at ok; omega

theorem three (a b c k h : Nat) (size : a+b+c=k)
    (lim : a≤h ∧ b≤h ∧ c≤h) (cap : h≤18) (room : k+2≥2*h+18) :
    16≤a ∧ a≤18 := by omega
theorem four (a b c d : Nat) (size : a+b+c+d=52)
    (lim : a≤13 ∧ b≤13 ∧ c≤13 ∧ d≤13) : a=13 := by omega

-- A potential exceptional row can only borrow runs from other rows.
-- Its small lap cannot take any of their lengths.
theorem noShort (u k : Nat) (mate : u=13 ∨ (16≤u ∧ u≤18)) (size : k≤6) :
    k<u := by omega

theorem inherited (d n k : Nat) (lo : 13*d+16*n≤k) (hi : k≤13*d+18*n)
    (lowK : 50≤k) (highK : k≤53 ∨ k=56) (even : d%2=0) :
    (d=0 ∧ n=3) ∨ (d=4 ∧ n=0 ∧ k=52) := by
  by_cases a : d=2
  · by_cases b : n≤1 <;> omega
  · by_cases v : n=0 <;> omega

theorem paired (d rest twins : Nat) (sum : d+4*rest=2*twins) : d%2=0 := by omega

-- The 52-laps form an invariant set among the active rows at each label.
structure Site where
  away : Nat
  paired : Nat
  long : Nat
  noOne : long=0 ∨ 3≤long

theorem localOdd (y : Site) (b : Nat) (bit : b%2=1)
    (part : y.away+2*y.paired+y.long=b) :
    3≤3*y.away+y.long := by
  have := y.noOne; omega

theorem missing (ys : List Site) (b : Nat) (bit : b%2=1)
    (parts : ∀ y ∈ ys, y.away+2*y.paired+y.long=b) :
    3*ys.length≤3*total ys Site.away+total ys Site.long := by
  induction ys with
  | nil => simp [total]
  | cons y l ih =>
    have := ih (fun x hx => parts x (by simp [hx]))
    have := localOdd y b bit (parts y (by simp))
    simp only [total,List.map_cons,List.length_cons,List.sum_cons] at *
    omega

theorem obstruction (b pairs q : Nat) (rows : q=165+b)
    (slots : 56*55=q+2*pairs)
    (ys : List Site) (num : ys.length=56)
    (parts : ∀ y ∈ ys, y.away+2*y.paired+y.long=b)
    (lost : total ys Site.away=4*b) (count : total ys Site.long=4*b) :
    176≤q := by
  have odd : b%2=1 := by omega
  have := missing ys b odd parts
  omega
end Isolation

-- Keep the local correction at the triple before summing over its three sides.
structure Triple where
  laps : List Lap
  f : Nat
  size : rest laps+2*f=56
  ordered : ∀ x ys, laps=x::ys → ∀ y ∈ ys, y.k≤x.k

def entire (u : Triple) := if u.f=0 ∧ u.laps.length=1 then 1 else 0
def excess (u : Triple) := bill u.laps+36*u.f+27*entire u-333

theorem account (u : Triple) :
    333+excess u=bill u.laps+36*u.f+27*entire u := by
  have h := u.size
  unfold excess
  by_cases cl : 1≤u.f
  · have := fCharge u.laps u.f cl h
    omega
  have z : u.f=0 := by omega
  have a := u.ordered
  unfold entire
  rw [z] at h ⊢
  cases eq : u.laps with
  | nil => simp [eq,rest,total] at h
  | cons x ys =>
    rw [eq] at h
    change x.k+rest ys+2*0=56 at h
    have b := a x ys eq
    cases ys with
    | nil =>
      simp [rest,total] at h
      have := whole x h
      simp [bill,total]; omega
    | cons y tail =>
      cases tail with
      | nil =>
        simp [rest,total] at h
        have := splitTwo x y (b y (by simp)) h
        simp [bill,total]; omega
      | cons z l =>
        have := more x (y::z::l) b (by omega) (by simp)
        simp only [bill,total,List.map_cons,List.sum_cons] at *
        omega

theorem lowCase (u : Triple) (free : u.f=0) (span : entire u=0)
    (lo : excess u<18) : ∃ x y, u.laps=[x,y] ∧ 50≤x.k ∧ x.k≤53 ∧ 0<x.l ∧
       (excess u<9 → normal x ∧ y.l=0) := by
  have h := u.size
  have a := u.ordered
  have t := account u
  rw [free] at h t
  rw [span] at t
  unfold entire at span
  cases eq : u.laps with
  | nil => simp [eq,rest,total] at h
  | cons x ys =>
    rw [eq] at t h span
    have b := a x ys eq
    cases ys with
    | nil => simp [free] at span
    | cons y tail =>
      cases tail with
      | nil =>
        simp [rest,total] at h
        simp [bill,total] at t
        have := splitTwo x y (b y (by simp)) h
        refine ⟨x,y,rfl,?_⟩
        rcases this.2.2 (by omega) with ⟨p,q,r⟩
        exact ⟨p,q,r,fun i => this.2.1 (by omega)⟩
      | cons z l =>
        change x.k+rest (y::z::l)+2*0=56 at h
        change 333+excess u=cost x+bill (y::z::l)+36*0+27*0 at t
        have := more x (y::z::l) b (by omega) (by simp)
        omega

-- a and b count runs of length 13 and all other runs, including multiplicity.
structure Reading where
  u : Triple
  a : Nat
  b : Nat
  long : Nat
  normalSide : ∀ x y, u.laps=[x,y] → normal x → y.l=0 →
    (a=0 ∧ b=3) ∨ (a=4 ∧ b=0 ∧ long=52)

def regular (s : Reading) := (s.a=0 ∧ s.b=3) ∨ (s.a=4 ∧ s.b=0 ∧ s.long=52)
def bad (s : Reading) := excess s.u+9*entire s.u
def mass (s : Reading) := s.a+s.b
def isFour (s : Reading) := if s.a=4 then 1 else 0

theorem inexpensive (s : Reading) (free : s.u.f=0) (tiny : bad s<9) :
    regular s := by
  unfold bad at tiny
  obtain ⟨x,y,e,_,_,_,v⟩ := lowCase s.u free (by omega) (by omega)
  exact s.normalSide x y e (v (by omega)).1 (v (by omega)).2

theorem frequency (ss : List Reading) (ok : ∀ s ∈ ss, regular s) :
    total ss Reading.a=4*total ss isFour ∧
    total ss mass=3*ss.length+total ss isFour := by
  induction ss with
  | nil => simp [total]
  | cons s l ih =>
    have := ih (fun x h => ok x (by simp [h]))
    have r := ok s (by simp)
    unfold regular at r
    change s.a+total l Reading.a=4*(isFour s+total l isFour) ∧
      mass s+total l mass=3*(l.length+1)+(isFour s+total l isFour)
    unfold mass isFour at *
    split <;> omega

theorem atMostOne (ss : List Reading)
    (tiny : total ss bad<18) (free : ∀ s ∈ ss, s.u.f=0) :
    (∀ y ∈ ss, regular y) ∨ ∃ s l, (s::l).Perm ss ∧ bad s<18 ∧
      (∀ x ∈ l, regular x) := by
  induction ss with
  | nil => simp
  | cons x l ih =>
    change bad x+total l bad<18 at tiny
    have a := free x (by simp)
    have b : ∀ y ∈ l, y.u.f=0 := fun y h => free y (by simp [h])
    by_cases p : bad x<9
    · have r := inexpensive x a p
      rcases ih (by omega) b with h|⟨s,ll,v,w,g⟩
      · exact .inl (by simp only [List.forall_mem_cons];exact ⟨r,h⟩)
      · exact .inr ⟨s,x::ll,(List.Perm.swap x s ll).trans (v.cons x),w,by simp only [List.forall_mem_cons];exact ⟨r,g⟩⟩
    · refine .inr ⟨x,l,.refl _,by omega,?_⟩
      intro y hy
      apply inexpensive y (b y hy)
      have e : bad y ∈ l.map bad := List.mem_map.mpr ⟨y,hy,rfl⟩
      have le (z : Nat) (ns : List Nat) (hz : z ∈ ns) : z≤ns.sum := by
        induction ns with
        | nil => simp at hz
        | cons v t gg =>
          simp only [List.sum_cons]
          rcases List.mem_cons.mp hz with rfl|k
          · omega
          · have := gg k; omega
      have u : bad y≤total l bad := le _ _ e
      omega

theorem permSum (p q : List Nat) (h : p.Perm q) : p.sum=q.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

-- For an exceptional row the other rows supply all its run lengths.
-- The bounds are on the occupied length, before inferring the run counts.
structure Layout where
  readings : List Reading
  size : readings.length=55
  free : ∀ s ∈ readings, s.u.f=0
  even : ∃ t, total readings Reading.a=2*t
  turns : ∃ t, 56*55=total readings mass+2*t
  partners : ∀ s l, (s::l).Perm readings → bad s<18 →
    (∀ x ∈ l, regular x) →
    50≤s.long ∧ (s.long≤53 ∨ s.long=56) ∧
    13*s.a+16*s.b≤s.long ∧ s.long≤13*s.a+18*s.b
  sites : (∀ s ∈ readings, regular s) → ∃ ys : List Isolation.Site,
    ys.length=56 ∧ (∀ y ∈ ys, y.away+2*y.paired+y.long=total readings isFour) ∧
    total ys Isolation.Site.away=4*total readings isFour ∧
    total ys Isolation.Site.long=4*total readings isFour

theorem recovered (d : Layout) (small : total d.readings bad<18) :
    ∀ s ∈ d.readings, regular s := by
  rcases atMostOne d.readings small d.free with h|⟨s,l,m,w,g⟩
  · exact h
  obtain ⟨t,e⟩ := d.even
  have h : s.a+total l Reading.a=2*t := (permSum _ _ (m.map Reading.a)).trans e
  rw [(frequency l g).1] at h
  obtain ⟨low,high,p,q⟩ := d.partners s l m w g
  have r := Isolation.inherited _ _ _ p q low high (Isolation.paired _ _ _ h)
  intro y hy
  rcases List.mem_cons.mp (m.mem_iff.mpr hy) with v|v
  · subst y; exact r
  · exact g y v

theorem few (d : Layout) (small : total d.readings bad<18) :
    176≤total d.readings mass := by
  have a := recovered d small
  have q := (frequency _ a).2
  rw [d.size] at q
  obtain ⟨m,h⟩ := d.turns
  obtain ⟨ys,n,p,k,c⟩ := d.sites a
  exact Isolation.obstruction _ m _ q h ys n p k c

-- Cycle census of a turn. Only cycles of length at least three go in tail.
structure Turn where
  f : Nat
  d : Nat
  tail : List Nat
  long : ∀ k ∈ tail, 3≤k
  size : f+2*d+tail.sum=55

def Turn.r (v : Turn) := v.tail.sum
def Turn.bit (v : Turn) := (55-(v.f+v.d+v.tail.length))%2

theorem tailSum (xs : List Nat) (h : ∀ k ∈ xs, 3≤k) :
    3*xs.length≤xs.sum ∧ (xs.length=0 → xs.sum=0) := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    rw [List.sum_cons,List.length_cons]
    omega

theorem turnTax (v : Turn) : 3≤v.r+3*v.f ∧ 3+2*v.bit≤v.r+5*v.f := by
  have h := tailSum v.tail v.long
  have z := v.size
  apply Sign.longTax v.f v.d v.r v.bit z
  · unfold Turn.r; omega
  · unfold Turn.r Turn.bit; omega
  · unfold Turn.bit; omega

theorem taxSum (vs : List Turn) :
    3*vs.length≤total vs Turn.r+3*total vs Turn.f ∧
    3*vs.length+2*total vs Turn.bit≤total vs Turn.r+5*total vs Turn.f := by
  induction vs with
  | nil => simp [total]
  | cons v l ih =>
    have := turnTax v
    simp only [total,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

structure Table where
  rows : List Triple
  size : rows.length=55
  q : Nat
  labels : List Turn
  count : labels.length=56
  long : total labels Turn.r=q
  fixed : total labels Turn.f=2*total rows Triple.f
  layout : total rows Triple.f=0 → ∃ d : Layout, q=total d.readings mass ∧
    total d.readings bad=total rows excess+9*total rows entire

def ex (t : Table) := total t.rows excess
def full (t : Table) := total t.rows entire
def trans (t : Table) := total t.rows Triple.f

def oddReadings (t : Table) := total t.labels Turn.bit
def marked (t : Table) := oddReadings t % 2

theorem slots (t : Table) : 168≤t.q+6*total t.rows Triple.f ∧
    168+2*oddReadings t≤t.q+10*trans t := by
  have := taxSum t.labels
  have := t.count
  have := t.long
  have := t.fixed
  unfold oddReadings trans
  omega

theorem allSlots (ts : List Table) :
    total ts marked≤total ts oddReadings ∧
    168*ts.length+2*total ts oddReadings≤total ts Table.q+10*total ts trans := by
  induction ts with
  | nil => simp [total]
  | cons t l ih =>
    have a := (slots t).2
    have b : marked t≤oddReadings t := by unfold marked; omega
    simp only [total,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

-- Three matching signs and the incident matching-sign sums at their endpoints.
-- The pair formula in §5 identifies each switched bit with one marked pair.
structure Flag where
  u : Triple
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat
  product : (56-(u.f+u.laps.length))%2=Sign.tri a b c

def Flag.j (v : Flag) :=
  (v.a+v.x+v.y)%2+(v.b+v.y+v.z)%2+(v.c+v.z+v.x)%2
def Flag.odd (v : Flag) := (56-(v.u.f+v.u.laps.length))%2
def wedges (j : Nat) := j*(j-1)

-- Ordered wedges give a pointwise estimate even at j=3.
theorem markedTriple (v : Flag) :
    entire v.u≤v.odd ∧ 3*v.odd+wedges v.j≤3*v.j := by
  have r : v.j%2=v.odd :=
    (Sign.switch v.a v.b v.c v.x v.y v.z).trans v.product.symm
  constructor
  · unfold entire Flag.odd
    split <;> omega
  · have t : v.j≤3 := by unfold Flag.j; omega
    have z : v.j=0 ∨ v.j=1 ∨ v.j=2 ∨ v.j=3 := by omega
    rcases z with h|h|h|h <;> rw [h] at r ⊢ <;> unfold wedges <;> omega

theorem flagSum (xs : List Flag) :
    total (xs.map Flag.u) entire≤total xs Flag.odd ∧
    3*total xs Flag.odd+total xs (fun v => wedges v.j)≤3*total xs Flag.j := by
  induction xs with
  | nil => simp [total]
  | cons v l ih =>
    have := markedTriple v
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem degreeSum (xs : List Nat) (h : ∀ d ∈ xs, d%2=0) :
    xs.sum≤total xs wedges := by
  induction xs with
  | nil => simp [total]
  | cons x l ih =>
    have w : x≤wedges x := Sign.wedge x (h x (by simp))
    have z := ih (fun d hd => h d (by simp [hd]))
    change x+l.sum≤wedges x+total l wedges
    omega

theorem tableLine (t : Table) :
    1584 ≤ 4*ex t+36*full t+9*t.q+126*trans t := by
  unfold ex full trans
  have := (slots t).1
  by_cases z : total t.rows Triple.f=0
  · by_cases near : total t.rows excess+9*total t.rows entire<18
    · obtain ⟨d,a,b⟩ := t.layout z
      have := few d (by omega)
      omega
    · omega
  · omega

theorem tables (ts : List Table) :
    1584*ts.length≤4*total ts ex+36*total ts full+9*total ts Table.q+
      126*total ts trans := by
  induction ts with
  | nil => simp [total]
  | cons t l ih =>
    have := tableLine t
    simp only [total,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

def loads (u : Triple) := total u.laps Lap.h
def turns (u : Triple) := total u.laps Lap.l
def threes (u : Triple) := total u.laps (fun t => mark t.k)
def agree (u : Triple) := total u.laps Lap.m

theorem allTriples (us : List Triple) :
    333*us.length+total us excess+total us agree =
    9*total us loads+15*total us turns+total us threes+
    36*total us Triple.f+27*total us entire := by
  induction us with
  | nil => simp [total]
  | cons u l ih =>
    have a := account u
    have b := cancel u.laps
    simp only [total,loads,turns,threes,agree,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

structure Census where
  ts : List Table
  us : List Triple
  P : Nat
  Z : Nat
  O : Nat
  tablesN : ts.length=5187000
  triplesN : us.length=95095000
  roots : total us Triple.f=10*P
  sides : total ts Table.q=total us turns
  repeats : total ts trans=3*total us Triple.f
  fees : total ts ex=3*total us excess
  single : total ts full=3*total us entire
  switchEnds : total us threes=total us agree
  -- Count the same incidences by pentagons, marked pairs, flags and vertices.
  five : total ts oddReadings=5*Z
  flags : List Flag
  list : flags.map Flag.u=us
  parity : total flags Flag.odd=O
  markedSides : total flags Flag.j=55*total ts marked
  degrees : List Nat
  even : ∀ d ∈ degrees, d%2=0
  degree : degrees.sum=2*total ts marked
  angles : total degrees wedges=total flags (fun v => wedges v.j)

theorem fromCounts (c : Census) :
    total c.us entire≤c.O ∧ 3*c.O≤815*c.Z ∧
    871416000+10*c.Z≤total c.us turns+300*c.P := by
  have a := allSlots c.ts
  have b := flagSum c.flags
  rw [c.list,c.parity] at b
  have := degreeSum c.degrees c.even
  have := c.five
  have := c.markedSides
  have := c.degree
  have := c.angles
  have := c.tablesN
  have := c.roots
  have := c.sides
  have := c.repeats
  omega

def H (c : Census) := total c.us loads
def L (c : Census) := total c.us turns
def S (c : Census) := total c.us entire

theorem main (c : Census) :
    31666635000≤9*H c+15*L c+27*S c+360*c.P ∧
    129405276000≤36*H c+63*L c+144*S c+2700*c.P := by
  have := allTriples c.us
  have := tables c.ts
  have := c.tablesN
  have := c.triplesN
  have := c.roots
  have := c.sides
  have := c.repeats
  have := c.fees
  have := c.single
  have := c.switchEnds
  unfold H L S
  omega

theorem parityLine (c : Census) :
    1179461556000 ≤ 12*H c+1325*L c+392100*c.P := by
  have := main c
  have := fromCounts c
  unfold H L S at *
  omega

theorem noSpanning (c : Census) (zero : S c=0) :
    14378364000≤4*H c+7*L c+300*c.P := by
  have := main c
  omega

theorem endpoint (c : Census) (zero : c.P=0) (minimum : L c=871416000) :
    c.Z=0 ∧ c.O=0 ∧ S c=0 ∧ 2069613000≤H c ∧ 1953770000+115843000≤H c := by
  have := parityLine c
  have := fromCounts c
  unfold H L S at *
  omega

theorem positive (c : Census)
    (test : 36*H c+63*L c+144*S c<129405276000 ∨
     12*H c+1325*L c<1179461556000) : 1≤c.P := by
  have := parityLine c
  have := main c
  omega

end S904

#print axioms S904.Sign.switch
#print axioms S904.Sign.repeated
#print axioms S904.Sign.parityMap
#print axioms S904.Sign.pair
#print axioms S904.Sign.rowParity
#print axioms S904.Sign.recover
#print axioms S904.Sign.spanning
#print axioms S904.Sign.minimumTurn
#print axioms S904.Sign.longTax
#print axioms S904.Sign.wedge
#print axioms S904.Sign.density
#print axioms S904.Sign.fiveRoots
#print axioms S904.Colour.budget
#print axioms S904.Colour.totals
#print axioms S904.Colour.uniqueRepeat
#print axioms S904.Colour.shortPair
#print axioms S904.Colour.twoSmall
#print axioms S904.Colour.constantSide
#print axioms S904.bigChanges
#print axioms S904.case6
#print axioms S904.case7
#print axioms S904.case8
#print axioms S904.case9
#print axioms S904.case10
#print axioms S904.case11
#print axioms S904.case12
#print axioms S904.case13
#print axioms S904.case14
#print axioms S904.case15
#print axioms S904.case16
#print axioms S904.case17
#print axioms S904.estimates
#print axioms S904.floorSum
#print axioms S904.fCharge
#print axioms S904.min36
#print axioms S904.splitTwo
#print axioms S904.more
#print axioms S904.whole
#print axioms S904.cancel
#print axioms S904.Isolation.profile
#print axioms S904.Isolation.three
#print axioms S904.Isolation.four
#print axioms S904.Isolation.noShort
#print axioms S904.Isolation.inherited
#print axioms S904.Isolation.paired
#print axioms S904.Isolation.localOdd
#print axioms S904.Isolation.missing
#print axioms S904.Isolation.obstruction
#print axioms S904.account
#print axioms S904.lowCase
#print axioms S904.inexpensive
#print axioms S904.frequency
#print axioms S904.atMostOne
#print axioms S904.permSum
#print axioms S904.recovered
#print axioms S904.few
#print axioms S904.tailSum
#print axioms S904.turnTax
#print axioms S904.taxSum
#print axioms S904.slots
#print axioms S904.allSlots
#print axioms S904.markedTriple
#print axioms S904.flagSum
#print axioms S904.degreeSum
#print axioms S904.tableLine
#print axioms S904.tables
#print axioms S904.allTriples
#print axioms S904.fromCounts
#print axioms S904.main
#print axioms S904.parityLine
#print axioms S904.noSpanning
#print axioms S904.endpoint
#print axioms S904.positive

import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S661
theorem distance (g w : Nat) (a : g ≤ w-1) (p : 1 ≤ w) : g+1 ≤ w := by omega
theorem visible (g k lost active : Nat)
    (total : g ≤ lost+active) (h : lost+1 ≤ k) :
    g+1-k ≤ active := by omega
theorem localMass (a b d v : Nat)
    (h : d ≤ a+b) (hv : a ≤ v) : d-v ≤ b := by omega
theorem foldBudget (xs : List Nat) (c : Nat)
    (h : ∀ x ∈ xs, c ≤ x) : xs.length * c ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem product (g k l b active mass : Nat)
    (a : g+1-k ≤ active)
    (h : active * (g+1-l) ≤ mass)
    (j : mass + l ≤ 2*b) :
    (g+1-k)*(g+1-l) + l ≤ 2*b := by
  have e := Nat.mul_le_mul_right (g+1-l) a
  omega
theorem lowPair (k l b : Nat) (a : k ≤ 28) (c : l ≤ 28)
    (cap : b ≤ 449) (test : (58-k)*(58-l)+l ≤ 2*b) : False := by
  have t := Nat.mul_le_mul (show 30 ≤ 58-k by omega) (show 30 ≤ 58-l by omega)
  omega
end S661
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S662
def sqCost (w d : Nat) := (58-w-d)*(59-2*w)+(w-1)
def excess (w : Nat) := 924-30*w
def test (w d : Nat) :=
  decide (excess w < sqCost w d ∨ excess w < d*(1+d*d))
theorem rangeCheck : ∀ i : Fin 28, ∀ j : Fin 6,
    test (i.val+1) (j.val+1) = true := by decide +kernel
theorem highMin (d : Nat) (h : d ≥ 7) :
    350 ≤ d*(1+d*d) := by
  have a := Nat.mul_le_mul h h
  exact Nat.mul_le_mul h (Nat.add_le_add_left a 1)
theorem bigBudget : ∀ i : Fin 19, min 462 (excess (i.val+1)) <
    sqCost (i.val+1) i.val := by decide +kernel
theorem lowCover (k l b : Nat) (x : k ≤ 28) (y : l ≤ 28)
    (bound : b ≤ 462) (test1 : (58-k)*(58-l)+l ≤ 2*b) : False := by
  have a := Nat.mul_le_mul_right (58-l) (show 30 ≤ 58-k by omega)
  omega
theorem sizeCover (w b s : Nat) (a : 30*w+s ≤ 2*b)
    (j : 116 ≤ 2*w+s) (h : b ≤ 462) : w ≤ 28 := by omega
theorem angles (h b w s : Nat) (a : 2*h ≤ s)
    (j : 30*w+s ≤ 2*b) (c : b ≤ 462) : 2*h ≤ 924-30*w := by omega
theorem packing (d z q : Nat) (x : 1+d*d ≤ z)
    (y : d*z ≤ q) : d*(1+d*d) ≤ q := Nat.le_trans (Nat.mul_le_mul_left d x) y
end S662
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S663
def bitSum {I : Type} (is : List I) (f : I → Bool) : Bool :=
  match is with
  | [] => false
  | i::t => f i ^^ bitSum t f

theorem linear {I : Type} (is : List I) (f g : I → Bool) :
    bitSum is (fun i => f i ^^ g i) = (bitSum is f ^^ bitSum is g) := by
  induction is with
  | nil => rfl
  | cons i t ih =>
    simp only [bitSum,ih]
    cases f i <;> cases g i <;> cases bitSum t f <;> cases bitSum t g <;> decide

theorem bitEq {I : Type} (is : List I) (f g : I → Bool)
    (e : ∀ i, f i = g i) : bitSum is f = bitSum is g := by rw [funext e]

theorem recover {I L : Type} (cols : L → List I)
    (p : I → L) (X : L → I → Bool) (D : I → I → Bool)
    (privateRow : ∀ j, cols (p j) = [j])
    (equation : ∀ y j,
      (X y j ^^ bitSum (cols y) (X (p j))) =
        bitSum (cols y) (fun k => D k j)) :
    (∀ i j, D i j = (X (p i) j ^^ X (p j) i)) ∧
    (∀ y j, X y j = bitSum (cols y) (fun k => X (p k) j)) := by
  have pair : ∀ i j, D i j = (X (p i) j ^^ X (p j) i) := by
    intro i j
    have h := equation (p i) j
    rw [privateRow] at h
    simpa [bitSum] using h.symm
  refine ⟨pair, ?_⟩
  intro y j
  have h := equation y j
  rw [bitEq _ _ _ (fun k => pair k j), linear] at h
  exact (show ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b from by decide) _ _ _ h

theorem expansion (a b c d e : Bool) :
    ((a ^^ b) ^^ (c ^^ d) ^^ e) =
    ((a ^^ c) ^^ (b ^^ d) ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
theorem positions (w used : Nat) (a : used+1 ≤ w)
    (b : w ≤ 57) : 58-w ≤ 57-used := by omega
end S663
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S664
theorem packing (ys : List Nat) (f : Nat → Nat) (pool : List Nat)
    (nd : ys.Nodup) (mem : ∀ y ∈ ys, f y ∈ pool)
    (unique : ∀ y ∈ ys, ∀ z ∈ ys, f y = f z → y = z) :
    ys.length ≤ pool.length := by
  induction ys generalizing pool with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
    have m := mem x (by simp)
    have sm : ∀ y ∈ t, f y ∈ pool.erase (f x) := by
      intro y hy
      have hy' : y ∈ x::t := by simp [hy]
      have ne : f y ≠ f x := by
        intro a
        have e := unique y hy' x (by simp) a
        exact hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (mem y hy')
    have l := ih _ ht sm (fun y a z b => unique y (by simp [a]) z (by simp [b]))
    rw [List.length_erase_of_mem m] at l
    have pos : 0 < pool.length := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem obstruction (ys pool : List Nat) (w : Nat) (f a : Nat → Nat)
    (nd : ys.Nodup) (mem : ∀ y ∈ ys, f y ∈ pool)
    (u : ∀ y ∈ ys, ∀ z ∈ ys, f y = f z → a y = a z)
    (v : ∀ y ∈ ys, ∀ z ∈ ys, a y = a z → y = z)
    (large : 58 ≤ ys.length+w) (small : pool.length+2 ≤ w)
    (cap : w ≤ 29) : False := by
  have e := packing ys f pool nd mem (fun y h z k t => v y h z k (u y h z k t))
  omega

theorem cross (t e a b : Bool) (eq : (t ^^ e ^^ a) = b)
    (h : t = false) (k : a = false) (l : b = false) : e = false := by
  simpa [h,k,l] using eq
end S664
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S665
theorem remove (a b c d : Bool) :
    (((a ^^ b) ^^ (c ^^ d)) ^^ (a ^^ c) ^^ (b ^^ d)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
def dot {I : Type} (xs : List I) (f : I → Bool) : Bool :=
  match xs with
  | [] => false
  | i :: t => f i ^^ dot t f
theorem detect {I V : Type} (rows : V → List I) (p : I → V)
    (R : I → I → Bool) (h : ∀ i, rows (p i) = [i])
    (kill : ∀ x y, dot (rows x) (fun i => dot (rows y) (R i)) = false) :
    ∀ i j, R i j = false := by
  intro i j
  have e := kill (p i) (p j)
  simpa [h,dot] using e

theorem edge (s t d left right : Bool)
    (r : (s ^^ t) = false) (split : d = (s ^^ t))
    (geom : d = (left ^^ right ^^ s))
    (a : left = false) (b : right = false) : s = false ∧ d = false := by
  rw [r] at split
  rw [a,b,split] at geom
  exact ⟨by simpa using geom.symm, split⟩

theorem gap (B : Nat) (ev : B%2=0)
    (sparse : 0 < B → B ≤ 462 → ∃ s : Bool, s = true ∧ s = false) :
    B = 0 ∨ 464 ≤ B := by
  by_cases b : 0 < B ∧ B ≤ 462
  · obtain ⟨s,x,y⟩ := sparse b.1 b.2
    simp [x] at y
  · omega
end S665
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S666
def cost (l n : Nat) := n + if l = 0 then 0 else 1
theorem angle (l n e : Nat)
    (hand : l+2*n ≤ 2*e) : cost l n ≤ e := by
  unfold cost
  split <;> omega
theorem surcharge (l n e : Nat) (hand : l+2*n ≤ 2*e) :
    cost l n + (l-1)/2 ≤ e := by
  unfold cost
  split <;> omega
theorem sumBudget (a : List (Nat × Nat × Nat))
    (h : ∀ x ∈ a, x.1 + 2*x.2.1 ≤ 2*x.2.2) :
    (a.map (fun x => cost x.1 x.2.1 + (x.1-1)/2)).sum ≤
    (a.map (fun x => x.2.2)).sum := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    have e := surcharge _ _ _ (h x (by simp))
    have t := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons,List.sum_cons]
    omega
theorem incidence (s centers zeros extra b : Nat)
    (cover : s ≤ centers+zeros)
    (budget : centers+zeros+extra ≤ b) : s+extra ≤ b := by omega
theorem tight (s centers zeros extra b : Nat)
    (cover : s ≤ centers+zeros)
    (budget : centers+zeros+extra ≤ b) (equal : b=s) :
    extra=0 ∧ centers+zeros=s := by omega
end S666
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S667
def normCost (n : Int) := 20933250 - 370500*n + 3250*n*n
def unitCost (n : Int) := 44354 - 676*n + 4*n*n
theorem evaluations :
    normCost 22 = 14355250 ∧ unitCost 22 = 31418 ∧
    125^2 < 169^2-4*3192 ∧ 169^2-4*3192 < 126^2 := by decide
theorem quartets (rank c : Nat) (a : rank+4*c=3250)
    (b : 31418*c ≤ 14355250) : 1426 ≤ rank := by omega
theorem paired (rank c : Nat) (a : rank+2*c=3250)
    (b : 15709*c ≤ 14355250) : 1424 ≤ rank := by omega
theorem skewEven (rank c : Nat) (a : rank+2*c=3250)
    (b : 15709*c ≤ 14355250) (even : c%2=0) :
    1426 ≤ rank := by omega
theorem contraction (c : Nat) (e : 31418*c ≤ 14355250) :
    c ≤ 456 := by omega
end S667
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S668
def H (r : Int) := r^3 - 169*r + 3192/r
def disc (r : Int) :=
  let c := r*r-169
  let d := -(3192/r)
  r*r*c*c - 4*c^3 - 4*r^3*d - 27*d*d + 18*r*c*d
def small (r : Nat) := [1,2,3,4,6,7,12,14].contains r
theorem roots : ∀ j : Fin 57,
    let r := j.val+1
    (3192%r=0 ∧ (H r).natAbs ≤ 3136 ∧ H r % 2 = 0) ↔ small r=true := by
  decide +kernel
theorem types : ∀ j : Fin 57,
    let r := j.val+1
    small r=true → (disc r < 0 ↔ [1,2,3,14].contains r=true) := by
  decide +kernel
def check (b : Nat) : Bool :=
  let c := 3192/b
  decide (3192%b ≠ 0 ∨ ∀ i : Fin 60,
     (i.val*i.val ≠ 169+b+c ∨ 3136 < i.val*(c-b)) ∧ i.val*i.val+b+c ≠ 169)
theorem trialLimit (a : Nat) (h : a*a ≤ 169+56+3192) : a < 60 := by
  apply Nat.lt_of_not_ge
  intro h'
  have t := Nat.mul_le_mul h' h'
  omega
theorem noPairs : ∀ i : Fin 56, check (i.val+1) = true := by decide +kernel
theorem divisorBound (a b : Nat) (h : a*b=3192) (ord : a ≤ b) :
    a ≤ 56 := by
  have u := Nat.mul_le_mul_left a ord
  apply Nat.le_of_not_gt
  intro h'
  have p : 57 ≤ a := by omega
  have t := Nat.mul_le_mul p p
  omega
theorem signs (p n : Int) (t : p+n=3136) (h : 0 ≤ p) (k : 0 ≤ n) :
    -3136 ≤ p-n ∧ p-n ≤ 3136 ∧ (p-n)%2=0 := by omega
end S668
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S669
def total (a b c : Int) := 3250*a*a + 185250*(b*b+2*a*c) + 20933250*c*c
def root (r a b c : Int) := (a+b*r+c*r*r)^2
def cubic (r h a b c : Int) :=
  4*a*a + 338*(b*b+2*a*c) + 6*h*b*c + 44354*c*c - root r a b c
theorem cost1 : total (6384) (0) (-56) = 65646672000 ∧
    root 1 (6384) (0) (-56) = 40043584 := by decide
theorem rank1 (m d : Nat)
    (dim : m+d=3250)
    (tr : 40043584*m ≤ 65646672000) : 1611 ≤ d := by omega
theorem cost2 : total (6213) (0) (-53) = 62254374000 ∧
    root 2 (6213) (0) (-53) = 36012001 := by decide
theorem rank2 (m d : Nat)
    (dim : m+d=3250)
    (tr : 36012001*m ≤ 62254374000) : 1522 ≤ d := by omega
theorem cost3 : total (5928) (0) (-48) = 57015504000 ∧
    root 3 (5928) (0) (-48) = 30206016 := by decide
theorem rank3 (m d : Nat)
    (dim : m+d=3250)
    (tr : 30206016*m ≤ 57015504000) : 1363 ≤ d := by omega
theorem cost14 : total (-4731) (0) (139) = 233549862000 ∧
    root 14 (-4731) (0) (139) = 506835169 := by decide
theorem rank14 (m d : Nat)
    (dim : m+d=3250)
    (tr : 506835169*m ≤ 233549862000) : 2790 ≤ d := by omega
theorem cost6 : total (-820) (-99) (7) = 2899994500 ∧
    root 6 (-820) (-99) (7) = 1350244 ∧
    cubic 6 (-266) (-820) (-99) (7) = 4051228 := by decide
theorem rank6 (m k d : Nat)
    (dim : m+3*k+d=3250)
    (tr : 1350244*m + 4051228*k ≤ 2899994500) : 1103 ≤ d := by omega
theorem cost7 : total (-803) (-111) (6) = 3346622500 ∧
    root 7 (-803) (-111) (6) = 1653796 ∧
    cubic 7 (-384) (-803) (-111) (6) = 4964178 := by decide
theorem rank7 (m k d : Nat)
    (dim : m+3*k+d=3250)
    (tr : 1653796*m + 4964178*k ≤ 3346622500) : 1227 ≤ d := by omega
theorem cost12 : total (-425) (-47) (19) = 5561364250 ∧
    root 12 (-425) (-47) (19) = 3052009 ∧
    cubic 12 (-34) (-425) (-47) (19) = 9152399 := by decide
theorem rank12 (m k d : Nat)
    (dim : m+3*k+d=3250)
    (tr : 3052009*m + 9152399*k ≤ 5561364250) : 1428 ≤ d := by omega
end S669
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S670
def total (a b c : Int) := 3250*a*a + 185250*(b*b+2*a*c) + 20933250*c*c
def root (r a b c : Int) := (a+b*r+c*r*r)^2
def cubic (r h a b c : Int) :=
  4*a*a + 338*(b*b+2*a*c) + 6*h*b*c + 44354*c*c - root r a b c
theorem multiplicities (i j : Nat) (count : i+j=3249)
    (tr : 57+7*i=8*j) : i=1729 ∧ j=1520 := by omega
theorem reduction : 153%2=1 ∧ 798%2=0 ∧ 4%2=0 := by decide
theorem cost : total (-36) 13 2 = 92576250 ∧
    root 4 (-36) 13 2 = 2304 ∧ cubic 4 186 (-36) 13 2 = 217762 := by decide
theorem elimination (m k : Nat) (par : m+k ≤ 1520)
    (h : 2304*m+217762*k ≤ 92576250) :
    215458*(m+3*k) ≤ 2*92576250+210850*1520 := by omega
theorem rank (m k r : Nat) (dim : m+3*k+r=3250)
    (par : m+k ≤ 1520) (tr : 2304*m+217762*k ≤ 92576250) :
    904 ≤ r := by
  have z := elimination m k par tr
  omega
theorem witness :
    1107+413=1520 ∧ 1107+3*413+904=3250 ∧
    2304*1107+217762*413 ≤ 92576250 := by decide
end S670
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S671
theorem growth (s t : Nat) (h : s ≤ t) (l : t ≤ 1625) :
    s*(3250-s) ≤ t*(3250-t) := by
  have e := Nat.mul_le_mul_left (t-s) (show s+t ≤ 3250 by omega)
  have w := Nat.mul_le_mul_right s h
  have z := Nat.mul_le_mul_right t h
  have p := Nat.mul_le_mul_right 3250 h
  simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm s t] at e w z
  rw [Nat.mul_sub,Nat.mul_sub t 3250 t]
  omega
theorem obstruction (t : Nat) (cap : t ≤ 1139)
    (mix : 74*(45*3250-57*t)^2 ≤ 64*(3250-74)*(t*(3250-t))) :
    False := by
  have u := growth t 1139 cap (by decide)
  have p : 45*3250-57*1139 ≤ 45*3250-57*t := by omega
  have q := Nat.mul_le_mul p p
  simp only [Nat.pow_two] at mix
  omega
theorem peel (s removed : Nat) (bound : s ≤ 1065)
    (stop : 74 ≤ removed → 74*(45*3250-57*(s+74))^2 ≤
        64*(3250-74)*((s+74)*(3250-(s+74)))) :
    removed ≤ 73 ∧ s+removed ≤ 1138 := by
  by_cases b : 74 ≤ removed
  · exact (obstruction _ (by omega) (stop b)).elim
  · omega
theorem connected (a b : Nat) (ga : 170 ≤ a) (gb : 1056 ≤ b)
    (absence : 3249*a*b ≤ 64*(3250-a)*(3250-b)) : False := by
  have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 3249 ga) gb
  have hi := Nat.mul_le_mul
    (show 64*(3250-a) ≤ 64*(3250-170) by omega)
    (show 3250-b ≤ 3250-1056 by omega)
  omega
end S671
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S672
theorem packing (ys : List Nat) (f : Nat → Nat) (pool : List Nat)
    (nd : ys.Nodup) (mem : ∀ y ∈ ys, f y ∈ pool)
    (unique : ∀ y ∈ ys, ∀ z ∈ ys, f y = f z → y = z) :
    ys.length ≤ pool.length := by
  induction ys generalizing pool with
  | nil => simp
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
    have m := mem x (by simp)
    have sm : ∀ y ∈ t, f y ∈ pool.erase (f x) := by
      intro y hy
      have hy' : y ∈ x::t := by simp [hy]
      have ne : f y ≠ f x := by
        intro a
        have e := unique y hy' x (by simp) a
        exact hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (mem y hy')
    have l := ih _ ht sm (fun y a z b => unique y (by simp [a]) z (by simp [b]))
    rw [List.length_erase_of_mem m] at l
    have pos : 0 < pool.length := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem three (x y z : Int)
    (a : x = -y) (b : x = -z) (c : y = -z) : x=0 ∧ y=0 ∧ z=0 := by omega
theorem witness (xs : List Int) (h : xs.sum ≠ 0) :
    ∃ a ∈ xs, a ≠ 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x = 0
    · simp [e] at h
      obtain ⟨a,b,c⟩ := ih h
      exact ⟨a,by simp [b],c⟩
    · exact ⟨x,by simp,e⟩
theorem crossBudget (xs pool : List Nat) (f : Nat → Nat)
    (nd : xs.Nodup) (mem : ∀ x ∈ xs, f x ∈ pool)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    (deg : 13 ≤ xs.length) : 13 ≤ pool.length :=
  Nat.le_trans deg (packing xs f pool nd mem unique)
theorem rows (s j b t rank : Nat)
    (a : s+12*j ≤ 2*b) (c : rank ≤ t+j) :
    12*rank+s ≤ 12*t+2*b := by omega
end S672
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S673
theorem parity (a h : Int) (ratio : h=3136-2*a)
    (bad : h%4=2) : a%2=1 := by omega
theorem oddValency (xs : List Int)
    (h : ∀ x ∈ xs, x%2=1) :
    xs.sum%2=(xs.length:Int)%2 := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    have e := h x (by simp)
    have f := ih (fun y a => h y (by simp [a]))
    simp only [List.sum_cons,List.length_cons]
    omega
theorem localObstruction (xs : List Int) (len : xs.length=57)
    (pairs : xs.sum%2=0) (h : ∀ x ∈ xs, x%2=1) : False := by
  have e := oddValency xs h
  omega
theorem excess (x : Nat) :
    2850*(1065+x) < (2112+x)*(1662+x) := by
  simp only [Nat.mul_add,Nat.add_mul]
  omega
theorem exclusion (s t b : Nat) (a : s ≤ b) (c : b ≤ 1065)
    (p : t ≤ s+73)
    (flow : (3250-t)*(2800-t) ≤ 2850*(2*b-s)) : False := by
  have l := Nat.mul_le_mul (show 2112+(1065-s) ≤ 3250-t by omega)
    (show 1662+(1065-s) ≤ 2800-t by omega)
  have m := excess (1065-s)
  omega
end S673
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S674
theorem rankCeiling (s t b r : Nat)
    (inc : s ≤ b) (core : t ≤ s+73)
    (cross : 12*r+s ≤ 12*t+2*b) :
    12*r ≤ 11*s+876+2*b ∧ 12*r ≤ 13*b+876 := by omega
theorem gap (s t b r : Nat) (inc : s ≤ b) (cap : b ≤ 1065)
    (core : t ≤ s+73) (cross : 12*r+s ≤ 12*t+2*b)
    (spectrum : 1227 ≤ r) : False := by
  have h := rankCeiling s t b r inc core cross
  omega
theorem conditional (P m d b : Nat) (cover : 2*b ≤ 30*P+2*d)
    (floorB : 1066 ≤ b) (odd : m ≤ d) (unit : m ≤ 30*P) :
    1066 ≤ 15*P+d ∧ m ≤ min d (30*P) := by omega
theorem tight (P d b : Nat) (cover : 2*b ≤ 30*P+2*d)
    (floorB : 1066 ≤ b) (cap : 15*P+d=1066) :
    b=1066 ∧ 2*b=30*P+2*d := by omega
end S674
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S675
theorem support (g a b c s : Nat)
    (first : g ≤ a) (second : g ≤ b) (sum : g ≤ c)
    (slots : a+b+c ≤ 2*s) : 3*g ≤ 2*s := by omega
theorem short (g a b c l t : Nat) (sm : a ≤ b) (ord : b ≤ c)
    (dist : g ≤ a+b+c) (deg : l=b+c)
    (size : t=a*b+a*c+b*c) :
    g ≤ 2*l ∧ l*(g-l) ≤ t := by
  have u := Nat.mul_le_mul_right l (show g-l ≤ a by omega)
  have e : a*l = a*b+a*c := by rw [deg,Nat.mul_add]
  rw [e] at u
  rw [Nat.mul_comm l]
  omega
theorem large (s g d l total : Nat) (hs : 3*g ≤ 2*s)
    (u : d ≤ s) (a : d*(s-d) + d*l ≤ total) :
    d*((3*g+1)/2-d+l) ≤ total := by
  have f := Nat.mul_le_mul_left d (show (3*g+1)/2-d ≤ s-d by omega)
  rw [Nat.mul_add]
  omega
theorem neighborCost (g d l cap : Nat)
    (b : (g-d)*(g-l)+l ≤ 2*cap) (a : l ≤ g) :
    (g-d-1)*(g-l) ≤ 2*cap-g := by
  rw [Nat.sub_mul,Nat.one_mul]
  omega
theorem capStep (t u v loss : Nat) (a : u ≤ t)
    (b : loss ≤ v) (j : v ≤ u) :
    u-v ≤ t-loss := by omega
end S675
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S676
def row (g t k : Nat) : Bool := decide (∀ i : Fin k,
  let l := i.val
  (2*l < g ∨ t < l*(g-l)) ∧
  ∀ j : Fin k, let d := j.val+1
    l < d ∨ 2*t < d*((3*g+1)/2-d+l) ∨ 2*t < (g-d)*(g-l)+l)
theorem floorShort (g t k L : Nat) (h : row g t k = true)
    (a : g ≤ 2*L) (b : L*(g-L) ≤ t) : k ≤ L := by
  apply Nat.le_of_not_gt
  intro u
  unfold row at h
  have w := (of_decide_eq_true h ⟨L,u⟩).1
  change 2*L < g ∨ t < L*(g-L) at w
  omega
theorem floorLong (g t k d l L : Nat) (h : row g t k = true)
    (a : 0 < d) (b : d ≤ l) (c : l ≤ L)
    (e : d*((3*g+1)/2-d+l) ≤ 2*t)
    (f : (g-d)*(g-l)+l ≤ 2*t) : k ≤ L := by
  apply Nat.le_of_not_gt
  intro u
  unfold row at h
  have w := (of_decide_eq_true h ⟨l,by omega⟩).2 ⟨d-1,by omega⟩
  change l < d-1+1 ∨ 2*t < (d-1+1)*((3*g+1)/2-(d-1+1)+l) ∨
    2*t < (g-(d-1+1))*(g-l)+l at w
  rw [Nat.sub_add_cancel a] at w
  omega
theorem step0 : row 58 720 26 = true := by decide +kernel
theorem step1 : row 57 694 26 = true := by decide +kernel
theorem step2 : row 56 668 25 = true := by decide +kernel
theorem step3 : row 55 643 25 = true := by decide +kernel
theorem step4 : row 54 618 25 = true := by decide +kernel
theorem step5 : row 53 593 24 = true := by decide +kernel
theorem step6 : row 52 569 25 = true := by decide +kernel
theorem step7 : row 51 544 24 = true := by decide +kernel
theorem step8 : row 50 520 24 = true := by decide +kernel
theorem step9 : row 49 496 24 = true := by decide +kernel
theorem step10 : row 48 472 24 = true := by decide +kernel
theorem step11 : row 47 448 24 = true := by decide +kernel
theorem step12 : row 46 424 24 = true := by decide +kernel
theorem step13 : row 45 400 24 = true := by decide +kernel
theorem step14 : row 44 376 24 = true := by decide +kernel
theorem step15 : row 43 352 24 = true := by decide +kernel
theorem step16 : row 42 328 24 = true := by decide +kernel
theorem step17 : row 41 304 24 = true := by decide +kernel
theorem step18 : row 40 280 24 = true := by decide +kernel
theorem step19 : row 39 256 25 = true := by decide +kernel
theorem budget (t u a : Nat) (h : t ≤ 720) (s : 464 ≤ a)
    (r : u+a = t) : u ≤ 256 := by omega
theorem losses : (26+26+25+25+25+24+25+24+24+24+24+24+24+24+24+24+24+24+24:Nat)=464 := by decide
end S676
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S677
def row (g t k : Nat) : Bool := decide (∀ i : Fin k,
  let l := i.val
  (2*l < g ∨ t < l*(g-l)) ∧
  ∀ j : Fin k, let d := j.val+1
    l < d ∨ 2*t < d*((3*g+1)/2-d+l) ∨ 2*t < (g-d)*(g-l)+l)
theorem floorShort (g t k L : Nat) (h : row g t k = true)
    (a : g ≤ 2*L) (b : L*(g-L) ≤ t) : k ≤ L := by
  apply Nat.le_of_not_gt
  intro u
  unfold row at h
  have w := (of_decide_eq_true h ⟨L,u⟩).1
  change 2*L < g ∨ t < L*(g-L) at w
  omega
theorem floorLong (g t k d l L : Nat) (h : row g t k = true)
    (a : 0 < d) (b : d ≤ l) (c : l ≤ L)
    (e : d*((3*g+1)/2-d+l) ≤ 2*t)
    (f : (g-d)*(g-l)+l ≤ 2*t) : k ≤ L := by
  apply Nat.le_of_not_gt
  intro u
  unfold row at h
  have w := (of_decide_eq_true h ⟨l,by omega⟩).2 ⟨d-1,by omega⟩
  change l < d-1+1 ∨ 2*t < (d-1+1)*((3*g+1)/2-(d-1+1)+l) ∨
    2*t < (g-(d-1+1))*(g-l)+l at w
  rw [Nat.sub_add_cancel a] at w
  omega

def meets (t L : Nat) : Prop :=
  (39 ≤ 2*L ∧ L*(39-L) ≤ t) ∨
  ∃ d l : Nat, 0 < d ∧ d ≤ l ∧ l ≤ L ∧
    d*(59-d+l) ≤ 2*t ∧ (39-d)*(39-l)+l ≤ 2*t
theorem extract (t L k : Nat) (a : meets t L) (cap : Nat)
    (u : t ≤ cap) (h : row 39 cap k=true) : k ≤ L := by
  rcases a with ⟨x,y⟩ | ⟨d,l,x,y,z,p,q⟩
  · exact floorShort 39 cap k L h x (by omega)
  · apply floorLong 39 cap k d l L h x y z
    · change d*(59-d+l) ≤ 2*cap
      omega
    · omega
theorem at256 : row 39 256 25 = true := by decide +kernel
theorem at243 : row 39 243 26 = true := by decide +kernel
theorem at226 : row 39 226 27 = true := by decide +kernel
theorem at207 : row 39 207 28 = true := by decide +kernel
theorem at188 : row 39 188 30 = true := by decide +kernel
theorem at150 : row 39 150 32 = true := by decide +kernel
theorem at112 : row 39 112 34 = true := by decide +kernel
theorem at74 : row 39 74 37 = true := by decide +kernel
theorem finish (t L : Nat) (init : t ≤ 256)
    (edge : L ≤ t) (two : t+52+17*L ≤ 720)
    (allSteps : t+19*L ≤ 720) (a : meets t L) : False := by
  have h256 := extract t L 25 a 256 (by omega) at256
  have h243 := extract t L 26 a 243 (by omega) at243
  have h226 := extract t L 27 a 226 (by omega) at226
  have h207 := extract t L 28 a 207 (by omega) at207
  have h188 := extract t L 30 a 188 (by omega) at188
  have h150 := extract t L 32 a 150 (by omega) at150
  have h112 := extract t L 34 a 112 (by omega) at112
  have h74 := extract t L 37 a 74 (by omega) at74
  omega
end S677
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S678
def productCost (d l : Nat) := (39-d)*(39-l)+l
def treeCost (d l : Nat) := d*(1+d*l)+d*(l-d)
theorem tree (s d l total : Nat)
    (a : 1+d*l ≤ s) (b : s*d + d*(l-d) ≤ total) :
    treeCost d l ≤ total := by
  unfold treeCost
  have h := Nat.mul_le_mul_left d a
  rw [Nat.mul_comm s d] at b
  have v : d*(l-d) ≤ d*l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega
theorem comparison (d l g : Nat) (a : 39 ≤ g) :
    productCost d l ≤ (g-d)*(g-l)+l := by
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le_sub_right a d)
    (Nat.sub_le_sub_right a l)) l
theorem scan : ∀ i j : Fin 18,
    let d := i.val+1
    let l := j.val+1
    l < d ∨ 726 ≤ productCost d l ∨ 726 ≤ treeCost d l := by decide +kernel
theorem impossible (d l total : Nat)
    (a : 1 ≤ d) (b : d ≤ l) (c : l ≤ 18)
    (p : productCost d l ≤ total) (t : treeCost d l ≤ total)
    (cap : total ≤ 720) : False := by
  have r := scan ⟨d-1,by omega⟩ ⟨l-1,by omega⟩
  change l-1+1 < d-1+1 ∨ 726 ≤ productCost (d-1+1) (l-1+1) ∨
    726 ≤ treeCost (d-1+1) (l-1+1) at r
  rw [Nat.sub_add_cancel a,Nat.sub_add_cancel (show 1 ≤ l by omega)] at r
  omega
theorem nextEven (b : Nat) (h : b%2=0) (x : 720 < b) : 722 ≤ b := by omega
end S678
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S679
def closed (a b c d e f g h i : Bool) : Bool :=
  (!true || !a || i) &&
  (!true || !b || h) &&
  (!true || !c || g) &&
  (!true || !d || i) &&
  (!true || !e || h) &&
  (!true || !f || g) &&
  (!a || !b || f) &&
  (!a || !c || e) &&
  (!a || !d || i) &&
  (!a || !g || f) &&
  (!a || !h || e) &&
  (!b || !c || d) &&
  (!b || !e || h) &&
  (!b || !g || f) &&
  (!b || !i || d) &&
  (!c || !f || g) &&
  (!c || !h || e) &&
  (!c || !i || d) &&
  (!d || !e || c) &&
  (!d || !f || b) &&
  (!d || !g || c) &&
  (!d || !h || b) &&
  (!e || !f || a) &&
  (!e || !g || c) &&
  (!e || !i || a) &&
  (!f || !h || b) &&
  (!f || !i || a) &&
  (!g || !h || true) &&
  (!g || !i || true) &&
  (!h || !i || true)
theorem remote : ∀ a b c d e f g h i : Bool,
    closed a b c d e f g h i = true →
    (a && b && c && d && e && f && g && h && i) = true ∨
    a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat ≤ 2 := by decide +kernel
theorem load (t c r : Nat) (active : 0 < r) (mass : r ≤ 3*t+c)
    (overlap : 0 < t → c=0 → 6 ≤ 2*(t-1)) : 4 ≤ t+4*c := by
  by_cases h : c=0
  · have e := overlap (by omega) h
    omega
  · omega
theorem boundary (t c r : Nat) (active : 22 ≤ r) (mass : r ≤ 3*t+c) :
    8 ≤ t+4*c := by omega
theorem growth (s t : Nat) (h : s ≤ t) (l : t ≤ 1625) :
    s*(3250-s) ≤ t*(3250-t) := by
  have e := Nat.mul_le_mul_left (t-s) (show s+t ≤ 3250 by omega)
  have w := Nat.mul_le_mul_right s h
  have z := Nat.mul_le_mul_right t h
  have p := Nat.mul_le_mul_right 3250 h
  simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm s t] at e w z
  rw [Nat.mul_sub,Nat.mul_sub t 3250 t]
  omega
theorem obstruction (t : Nat) (cap : t ≤ 904)
    (mix : 100*(36*3250-57*t)^2 ≤ 64*(3250-100)*(t*(3250-t))) :
    False := by
  have u := growth t 904 cap (by decide)
  have p : 36*3250-57*904 ≤ 36*3250-57*t := by omega
  have q := Nat.mul_le_mul p p
  simp only [Nat.pow_two] at mix
  omega

theorem conclusion (s j p d rem rank : Nat)
    (wt : 4*(s+j) ≤ 10*p+8*d)
    (peel : s ≤ 804 → rem ≤ 99)
    (upper : s ≤ 804 → rank ≤ s+rem+j)
    (low : s ≤ 804 → 904 ≤ rank) :
    3220 ≤ 10*p+8*d := by
  by_cases h : s ≤ 804
  · have a := peel h
    have b := upper h
    have c := low h
    omega
  · omega
end S679
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S680
structure Table where
  p : Nat
  delta : Int
  e : Nat
  ledger : (p:Int)+delta+e=1540
def bad (x : Table) : Nat := if x.e=1540 then 0 else 1
def paid (x : Table) : Nat := if x.delta=0 then 0 else 1
def oddFix (x : Table) : Nat := if x.delta%2=0 then 0 else 1
def oddE (x : Table) : Nat := x.e%2
def loss (x : Table) := x.p+paid x-bad x
theorem entry (x : Table) : bad x + loss x = x.p + paid x ∧
    oddE x ≤ bad x ∧ oddE x ≤ x.p + oddFix x ∧
    (oddE x=0 → 2*bad x+oddFix x ≤ x.p+2*paid x) := by
  have e := x.ledger
  unfold loss oddE bad paid oddFix
  split <;> split <;> split <;> omega
def tot (s : List Table) (f : Table → Nat) := (s.map f).sum
theorem aggregate (s : List Table) :
    tot s bad + tot s loss = tot s Table.p + tot s paid ∧
    tot s oddE ≤ tot s bad ∧
    tot s oddE ≤ tot s Table.p + tot s oddFix ∧
    (tot s oddE=0 → 2*tot s bad+tot s oddFix ≤ tot s Table.p+2*tot s paid) := by
  induction s with
  | nil => simp [tot]
  | cons x xs ih =>
    have h := entry x
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem synthesis (s : List Table) (P : Nat)
    (copyCount : tot s Table.p=30*P)
    (binary : tot s oddE ≠ 0 → 722 ≤ tot s oddE)
    (spectral : tot s oddE = 0 → 1066 ≤ tot s bad)
    (closure : tot s oddE = 0 → 3220 ≤ 10*P+8*tot s paid) :
    722 ≤ tot s bad ∧ 722+tot s loss ≤ 30*P+tot s paid ∧
    (722 ≤ 30*P+tot s oddFix ∨
      (2132+tot s oddFix ≤ 30*P+2*tot s paid ∧
        3220 ≤ 10*P+8*tot s paid)) := by
  have h := aggregate s
  by_cases a : tot s oddE=0
  · have b := spectral a
    have c := closure a
    omega
  · have b := binary a
    omega
theorem zeroCase (P d m : Nat)
    (branch : 722 ≤ 30*P+m ∨ 2132+m ≤ 30*P+2*d)
    (none : P=0) : 722 ≤ m ∨ 1066 ≤ d := by omega
end S680
namespace Bridge
def admissible (g t L : Nat) : Prop :=
  (g ≤ 2*L ∧ L*(g-L) ≤ t) ∨
  ∃ d l : Nat, 0 < d ∧ d ≤ l ∧ l ≤ L ∧
    d*((3*g+1)/2-d+l) ≤ 2*t ∧ (g-d)*(g-l)+l ≤ 2*t

theorem useBlock (g t L c k : Nat) (a : admissible g t L)
    (b : t ≤ c) (e : S676.row g c k=true) : k ≤ L := by
  rcases a with ⟨p,q⟩ | ⟨d,l,h,i,j,f,m⟩
  · exact S676.floorShort g c k L e p (by omega)
  · exact S676.floorLong g c k d l L e h i j (by omega) (by omega)

structure Tail (B : Nat) where
  edges : Nat → Nat
  loss : Nat → Nat
  init : edges 0 = B
  step : ∀ i, i < 19 → edges (i+1) + loss i = edges i
  low : ∀ i, i < 19 → loss 19 ≤ loss i
  degree : loss 19 ≤ edges 19
  test : ∀ i, i ≤ 19 → admissible (58-i) (edges i) (loss i)

theorem stop (B : Nat) (cap : B ≤ 720) (u : Tail B) : False := by
  have x0 : u.edges 0 ≤ 720 := by rw [u.init]; exact cap
  have h0 := useBlock _ _ _ _ _ (u.test 0 (by decide)) x0 S676.step0
  have a0 : u.edges 1 + u.loss 0 = u.edges 0 := u.step 0 (by decide)
  have y0 : 26 ≤ u.loss 0 := h0
  have x1 : u.edges 1 ≤ 694 := by omega
  have z0 := u.low 0 (by decide)
  have h1 := useBlock _ _ _ _ _ (u.test 1 (by decide)) x1 S676.step1
  have a1 : u.edges 2 + u.loss 1 = u.edges 1 := u.step 1 (by decide)
  have y1 : 26 ≤ u.loss 1 := h1
  have x2 : u.edges 2 ≤ 668 := by omega
  have z1 := u.low 1 (by decide)
  have h2 := useBlock _ _ _ _ _ (u.test 2 (by decide)) x2 S676.step2
  have a2 : u.edges 3 + u.loss 2 = u.edges 2 := u.step 2 (by decide)
  have y2 : 25 ≤ u.loss 2 := h2
  have x3 : u.edges 3 ≤ 643 := by omega
  have z2 := u.low 2 (by decide)
  have h3 := useBlock _ _ _ _ _ (u.test 3 (by decide)) x3 S676.step3
  have a3 : u.edges 4 + u.loss 3 = u.edges 3 := u.step 3 (by decide)
  have y3 : 25 ≤ u.loss 3 := h3
  have x4 : u.edges 4 ≤ 618 := by omega
  have z3 := u.low 3 (by decide)
  have h4 := useBlock _ _ _ _ _ (u.test 4 (by decide)) x4 S676.step4
  have a4 : u.edges 5 + u.loss 4 = u.edges 4 := u.step 4 (by decide)
  have y4 : 25 ≤ u.loss 4 := h4
  have x5 : u.edges 5 ≤ 593 := by omega
  have z4 := u.low 4 (by decide)
  have h5 := useBlock _ _ _ _ _ (u.test 5 (by decide)) x5 S676.step5
  have a5 : u.edges 6 + u.loss 5 = u.edges 5 := u.step 5 (by decide)
  have y5 : 24 ≤ u.loss 5 := h5
  have x6 : u.edges 6 ≤ 569 := by omega
  have z5 := u.low 5 (by decide)
  have h6 := useBlock _ _ _ _ _ (u.test 6 (by decide)) x6 S676.step6
  have a6 : u.edges 7 + u.loss 6 = u.edges 6 := u.step 6 (by decide)
  have y6 : 25 ≤ u.loss 6 := h6
  have x7 : u.edges 7 ≤ 544 := by omega
  have z6 := u.low 6 (by decide)
  have h7 := useBlock _ _ _ _ _ (u.test 7 (by decide)) x7 S676.step7
  have a7 : u.edges 8 + u.loss 7 = u.edges 7 := u.step 7 (by decide)
  have y7 : 24 ≤ u.loss 7 := h7
  have x8 : u.edges 8 ≤ 520 := by omega
  have z7 := u.low 7 (by decide)
  have h8 := useBlock _ _ _ _ _ (u.test 8 (by decide)) x8 S676.step8
  have a8 : u.edges 9 + u.loss 8 = u.edges 8 := u.step 8 (by decide)
  have y8 : 24 ≤ u.loss 8 := h8
  have x9 : u.edges 9 ≤ 496 := by omega
  have z8 := u.low 8 (by decide)
  have h9 := useBlock _ _ _ _ _ (u.test 9 (by decide)) x9 S676.step9
  have a9 : u.edges 10 + u.loss 9 = u.edges 9 := u.step 9 (by decide)
  have y9 : 24 ≤ u.loss 9 := h9
  have x10 : u.edges 10 ≤ 472 := by omega
  have z9 := u.low 9 (by decide)
  have h10 := useBlock _ _ _ _ _ (u.test 10 (by decide)) x10 S676.step10
  have a10 : u.edges 11 + u.loss 10 = u.edges 10 := u.step 10 (by decide)
  have y10 : 24 ≤ u.loss 10 := h10
  have x11 : u.edges 11 ≤ 448 := by omega
  have z10 := u.low 10 (by decide)
  have h11 := useBlock _ _ _ _ _ (u.test 11 (by decide)) x11 S676.step11
  have a11 : u.edges 12 + u.loss 11 = u.edges 11 := u.step 11 (by decide)
  have y11 : 24 ≤ u.loss 11 := h11
  have x12 : u.edges 12 ≤ 424 := by omega
  have z11 := u.low 11 (by decide)
  have h12 := useBlock _ _ _ _ _ (u.test 12 (by decide)) x12 S676.step12
  have a12 : u.edges 13 + u.loss 12 = u.edges 12 := u.step 12 (by decide)
  have y12 : 24 ≤ u.loss 12 := h12
  have x13 : u.edges 13 ≤ 400 := by omega
  have z12 := u.low 12 (by decide)
  have h13 := useBlock _ _ _ _ _ (u.test 13 (by decide)) x13 S676.step13
  have a13 : u.edges 14 + u.loss 13 = u.edges 13 := u.step 13 (by decide)
  have y13 : 24 ≤ u.loss 13 := h13
  have x14 : u.edges 14 ≤ 376 := by omega
  have z13 := u.low 13 (by decide)
  have h14 := useBlock _ _ _ _ _ (u.test 14 (by decide)) x14 S676.step14
  have a14 : u.edges 15 + u.loss 14 = u.edges 14 := u.step 14 (by decide)
  have y14 : 24 ≤ u.loss 14 := h14
  have x15 : u.edges 15 ≤ 352 := by omega
  have z14 := u.low 14 (by decide)
  have h15 := useBlock _ _ _ _ _ (u.test 15 (by decide)) x15 S676.step15
  have a15 : u.edges 16 + u.loss 15 = u.edges 15 := u.step 15 (by decide)
  have y15 : 24 ≤ u.loss 15 := h15
  have x16 : u.edges 16 ≤ 328 := by omega
  have z15 := u.low 15 (by decide)
  have h16 := useBlock _ _ _ _ _ (u.test 16 (by decide)) x16 S676.step16
  have a16 : u.edges 17 + u.loss 16 = u.edges 16 := u.step 16 (by decide)
  have y16 : 24 ≤ u.loss 16 := h16
  have x17 : u.edges 17 ≤ 304 := by omega
  have z16 := u.low 16 (by decide)
  have h17 := useBlock _ _ _ _ _ (u.test 17 (by decide)) x17 S676.step17
  have a17 : u.edges 18 + u.loss 17 = u.edges 17 := u.step 17 (by decide)
  have y17 : 24 ≤ u.loss 17 := h17
  have x18 : u.edges 18 ≤ 280 := by omega
  have z17 := u.low 17 (by decide)
  have h18 := useBlock _ _ _ _ _ (u.test 18 (by decide)) x18 S676.step18
  have a18 : u.edges 19 + u.loss 18 = u.edges 18 := u.step 18 (by decide)
  have y18 : 24 ≤ u.loss 18 := h18
  have x19 : u.edges 19 ≤ 256 := by omega
  have z18 := u.low 18 (by decide)
  have aa : S677.meets (u.edges 19) (u.loss 19) := u.test 19 (by decide)
  exact S677.finish _ _ x19 u.degree (by omega) (by omega) aa

def Binary (B : Nat) : Prop :=
  B%2=0 ∧ (0 < B → B ≤ 720 → Nonempty (Tail B) ∨
    ∃ d l w, 1 ≤ d ∧ d ≤ l ∧ l ≤ 18 ∧ S678.productCost d l ≤ w ∧
      S678.treeCost d l ≤ w ∧ w ≤ B)

theorem binaryBound (B : Nat) (h : Binary B) (ne : B ≠ 0) : 722 ≤ B := by
  apply S678.nextEven _ h.1
  apply Nat.lt_of_not_ge
  intro cap
  rcases h.2 (by omega) cap with ⟨u⟩ | ⟨d,l,w,a,b,c,p,q,z⟩
  · exact stop B cap (Classical.choice u)
  · exact S678.impossible d l w a b c p q (by omega)

inductive Spectrum (r : Nat) : Bool → Prop where
  | packets (bad : Bool) (c : Nat) (a : r+4*c=3250)
      (b : 31418*c ≤ 14355250) : Spectrum r bad
  | root1 (m : Nat) (dim : m+r=3250)
      (tr : 40043584*m ≤ 65646672000) : Spectrum r false
  | root2 (m : Nat) (dim : m+r=3250)
      (tr : 36012001*m ≤ 62254374000) : Spectrum r true
  | root3 (m : Nat) (dim : m+r=3250)
      (tr : 30206016*m ≤ 57015504000) : Spectrum r false
  | root14 (m : Nat) (dim : m+r=3250)
      (tr : 506835169*m ≤ 233549862000) : Spectrum r true
  | root4 (m k : Nat) (dim : m+3*k+r=3250) (par : m+k ≤ 1520)
      (tr : 2304*m+217762*k ≤ 92576250) : Spectrum r true
  | root6 (m k : Nat) (dim : m+3*k+r=3250)
      (tr : 1350244*m+4051228*k ≤ 2899994500) : Spectrum r true
  | root7 (m k : Nat) (dim : m+3*k+r=3250)
      (tr : 1653796*m+4964178*k ≤ 3346622500) : Spectrum r false
  | root12 (m k : Nat) (dim : m+3*k+r=3250)
      (tr : 3052009*m+9152399*k ≤ 5561364250) : Spectrum r true

theorem spectral (r : Nat) (bad : Bool) (s : Spectrum r bad) :
    904 ≤ r ∧ (bad=false → 1227 ≤ r) := by
  cases s with
  | packets _ c a b => have e := S667.quartets r c a b; omega
  | root1 m dim tr => have e := S669.rank1 m r dim tr; constructor <;> intros <;> first | contradiction | omega
  | root2 m dim tr => have e := S669.rank2 m r dim tr; constructor <;> intros <;> first | contradiction | omega
  | root3 m dim tr => have e := S669.rank3 m r dim tr; constructor <;> intros <;> first | contradiction | omega
  | root14 m dim tr => have e := S669.rank14 m r dim tr; constructor <;> intros <;> first | contradiction | omega
  | root4 m k dim par tr => have e := S670.rank m k r dim par tr; constructor <;> intros <;> first | contradiction | omega
  | root6 m k dim tr => have e := S669.rank6 m k r dim tr; constructor <;> intros <;> first | contradiction | omega
  | root7 m k dim tr => have e := S669.rank7 m k r dim tr; constructor <;> intros <;> first | contradiction | omega
  | root12 m k dim tr => have e := S669.rank12 m k r dim tr; constructor <;> intros <;> first | contradiction | omega

def Mixing (x k s : Nat) :=
  x*((58-k)*3250-57*(s+x))^2 ≤ 64*(3250-x)*((s+x)*(3250-(s+x)))

def EvenBudget (b P d : Nat) : Prop :=
  (b ≤ 1065 → ∃ s v j r bad, s ≤ b ∧ (74 ≤ v → Mixing 74 13 s) ∧
    Spectrum r bad ∧ r ≤ s+v+j ∧ s+12*j ≤ 2*b ∧
    (bad=true → (3250-(s+v))*(2800-(s+v)) ≤ 2850*(2*b-s))) ∧
  (∃ s v j r bad, 4*(s+j) ≤ 10*P+8*d ∧
    (s ≤ 804 → (100 ≤ v → Mixing 100 22 s) ∧ Spectrum r bad ∧ r ≤ s+v+j))

theorem evenBound (b P d : Nat) (h : EvenBudget b P d) :
    1066 ≤ b ∧ 3220 ≤ 10*P+8*d := by
  constructor
  · apply Nat.le_of_not_gt
    intro a
    obtain ⟨s,v,j,r,bad,i,p,x,q,y,z⟩ := h.1 (by omega)
    have t := S671.peel s v (by omega) p
    have u : bad = false := by
      cases m : bad with
      | true => exact (S673.exclusion s (s+v) b i (by omega) (by omega) (z m)).elim
      | false => rfl
    have l := (spectral _ _ x).2 u
    exact S674.gap s (s+v) b r i (by omega) (by omega) (by omega) l
  · obtain ⟨s,v,j,r,bad,wt,p⟩ := h.2
    apply S679.conclusion s j P d v r wt
    · intro a
      by_cases h' : 100 ≤ v
      · exact (S679.obstruction (s+100) (by omega) ((p a).1 h')).elim
      · omega
    · exact fun a => (p a).2.2
    · exact fun a => (spectral r bad (p a).2.1).1

open S680
theorem combined (s : List Table) (P : Nat)
    (count : tot s Table.p=30*P)
    (odd : Binary (tot s oddE))
    (even : tot s oddE=0 → EvenBudget (tot s bad) P (tot s paid)) :
    722 ≤ tot s bad ∧ 722+tot s loss ≤ 30*P+tot s paid ∧
    (722 ≤ 30*P+tot s oddFix ∨
      (2132+tot s oddFix ≤ 30*P+2*tot s paid ∧
        3220 ≤ 10*P+8*tot s paid)) := by
  exact synthesis s P count (binaryBound _ odd)
    (fun h => (evenBound _ _ _ (even h)).1)
    (fun h => (evenBound _ _ _ (even h)).2)

theorem positive (s : List Table) (P : Nat)
    (count : tot s Table.p=30*P)
    (odd : Binary (tot s oddE))
    (even : tot s oddE=0 → EvenBudget (tot s bad) P (tot s paid))
    (m : tot s oddFix ≤ 721) (d : tot s paid ≤ 1065) : 0 < P := by
  have a := combined s P count odd even
  omega
#print axioms combined
#print axioms positive
end Bridge


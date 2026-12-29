import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S681
theorem cancelUnit (x y a b : Int)
    (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1)
    (h : (x*y*a-x*y*b)%4=0) : a%4=b%4 := by
  rcases hx with h1|h1 <;> rcases hy with h2|h2 <;>
    simp [h1,h2] at h <;> omega
theorem step (x y : Int) (h : (x-y)%4=0) : x%4=y%4 := by omega
theorem path (xs : List Int) (a : Int)
    (h : ∀ u ∈ xs, u%4=a%4) : xs.sum%4=((xs.length:Int)*a)%4 := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    have l := h x (by simp)
    have b := ih (fun y k => h y (by simp [k]))
    simp only [List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul]
    omega
theorem oddDegree (xs : List Int) (a : Int)
    (h : ∀ u ∈ xs, u%4=a%4) (s : xs.sum%4=0)
    (d : xs.length=57) : a%4=0 := by
  have e := path xs a h
  rw [d] at e
  norm_cast at e
  omega
theorem symCount (a t : Int) (s : a=57*3136-4*t) : a%4=0 := by omega
theorem skewReverse (x : Int) (h : x%2=0) : (-x)%4=x%4 := by omega
end S681
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S682
def sum (xs : List Bool) := xs.foldr (fun x y => x ^^ y) false
theorem double (xs : List Bool) :
    sum (xs ++ xs) = false := by
  have dist : ∀ a b : List Bool, sum (a++b) = (sum a ^^ sum b) := by
    intro a b
    induction a with
    | nil => simp [sum]
    | cons x t ih =>
      change (x ^^ sum (t++b)) = (x ^^ sum t ^^ sum b)
      rw [ih,Bool.xor_assoc]
  rw [dist]
  simp
theorem row (r s t : Bool) (decomp : (s ^^ t) = r)
    (diag : (t ^^ r)=false) : s=false ∧ t=r := by
  cases r <;> cases s <;> cases t <;> simp_all
theorem transfer (a b c d : Bool) (h : (a ^^ b)=(c ^^ d)) :
    (a ^^ c)=(b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
theorem lift (m n h : Int) (a : m%2=n%2)
    (b : h=4*m) : (h-4*n)%8=0 := by omega
end S682
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S683
inductive Packet (r : Nat) : Prop where
  | full (z : Nat) (a : r+4*z=3250) (b : 31418*z ≤ 14355250)
  | one (m : Nat) (a : m+r=3250) (b : 40043584*m ≤ 65646672000)
  | three (m : Nat) (a : m+r=3250) (b : 30206016*m ≤ 57015504000)
  | seven (m k : Nat) (a : m+3*k+r=3250)
      (b : 1653796*m+4964178*k ≤ 3346622500)
theorem rankFloor (r : Nat) (h : Packet r) : 1227 ≤ r := by
  cases h <;> omega
theorem cover (r c : Nat) (h : Packet r) (e : r ≤ 2*c) : 614 ≤ c := by
  have a := rankFloor r h
  omega
theorem matching (r m : Nat) (h : Packet r) (a : r ≤ 3*m) : 409 ≤ m := by
  have b := rankFloor r h
  omega
theorem cycleCost (l : Nat) (a : 2 ≤ l) : l ≤ 3*(l/2) := by omega
theorem combine (L : List Nat) (h : ∀ x ∈ L, 2 ≤ x) :
    L.sum ≤ 3*(L.map (fun x => x/2)).sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have a := cycleCost x (h x (by simp))
    have b := ih (fun y m => h y (by simp [m]))
    simp only [List.map_cons,List.sum_cons]
    omega
end S683
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S684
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

theorem reference (zs pool : List Nat) (block : Nat → Nat)
    (nd : zs.Nodup) (large : pool.length < zs.length)
    (unique : ∀ y ∈ zs, ∀ z ∈ zs, block y = block z → y=z) :
    ¬ (∀ z ∈ zs, block z ∈ pool) := by
  intro h
  have e := packing zs block pool nd h unique
  omega
theorem cancel (a b c : Int) (unit : c=1 ∨ c= -1)
    (law : a*c=b*c) : a=b := by
  rcases unit with h|h <;> simp [h] at law <;> omega
theorem three (a b c : Int)
    (x : a= -b) (y : a= -c) (z : b= -c) : a=0 ∧ b=0 ∧ c=0 := by omega
theorem forced (r q hit lost : Nat)
    (p : 0 < r) (s : 57 ≤ q+1+hit+lost)
    (m : hit ≤ r-1) : 57 ≤ q+r+lost := by omega
end S684
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S685
theorem combined (u v a b x y : Nat)
    (l : 57 ≤ v+x+a) (r : 57 ≤ u+y+b) :
    57 ≤ u+x+a ∨ 57 ≤ v+y+b := by omega
def separated (a b : Nat) : Prop :=
  3249*a*b ≤ 64*(3250-a)*(3250-b)
theorem cap (a b m n : Nat) (h : separated a b)
    (x : m ≤ a) (y : n ≤ b)
    (z : 64*(3250-m)*(3250-n) < 3249*m*n) : False := by
  have p := Nat.mul_le_mul (Nat.mul_le_mul_left 3249 x) y
  have q := Nat.mul_le_mul
    (show 64*(3250-a) ≤ 64*(3250-m) by omega)
    (show 3250-b ≤ 3250-n by omega)
  unfold separated at h
  omega
theorem partition (a b : Nat) (h : separated a b)
    (x : 663 ≤ a) (y : a ≤ 1988) (s : 2651 ≤ a+b) : False :=
  cap a b 663 663 h x (by omega) (by decide)
theorem giant (a b : Nat) (h : separated a b)
    (s : 2651 ≤ a+b) (p : 1326 ≤ b) : a ≤ 14 := by
  have t1 : a ≤ 90 := Nat.le_of_not_gt fun x =>
    cap a b 91 1326 h x p (by decide)
  have t2 : a ≤ 17 := Nat.le_of_not_gt fun x =>
    cap a b 18 2561 h x (by omega) (by decide)
  exact Nat.le_of_not_gt fun x =>
    cap a b 15 2634 h x (by omega) (by decide)
theorem floorSize (w a c : Nat) (minor : a ≤ 14)
    (r : 614 ≤ c) (bound : c ≤ w+a) : 600 ≤ w := by omega
end S685
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S686
def flag (l : Nat) := if l=0 then 0 else 1
theorem localCost (l n t E clipSum : Nat)
    (total : 2*t=E+clipSum) (lo : l+2*n ≤ clipSum)
    (pay : E>0 → l+2*n+1 ≤ clipSum) :
    n+flag l ≤ t ∧ E ≤ 2*(t-n-flag l) ∧
    l ≤ 2*flag l+2*(t-n-flag l) := by
  unfold flag
  split <;> omega
theorem point (l n r e u : Nat)
    (one : l ≤ 2*flag l+2*u)
    (charge : r ≤ 2*l+3*n+e)
    (active : 1 ≤ flag l+n) :
    r-4 ≤ 4*u+3*(flag l+n-1)+e := by
  unfold flag at *
  by_cases h : l = 0 <;> simp [h] at * <;> omega
theorem sumCost (b s gaps localSlack excess total : Nat)
    (a : b=s+gaps+localSlack)
    (c : excess ≤ 2*localSlack)
    (t : total ≤ 4*localSlack+3*gaps+excess) :
    total ≤ 6*(b-s) := by omega
theorem high (r k h b s : Nat) (a : h*(k-3) ≤ r) (c : r ≤ 6*(b-s)) :
    h*(k-3) ≤ 6*(b-s) := by omega
end S686
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S687
def energy (s c : Nat) := 64*(3250*(s+3*c)-(s+c)^2)
def gap (s c k : Nat) := 3250*(57-k)-57*(s+c)
def upper (s c k : Nat) :=
  3250*energy s c/(energy s c+(gap s c k)^2)
theorem ratio (w p a : Nat) (pos : 0 < a)
    (le : w ≤ 3250) (h : w*a^2 ≤ (3250-w)*p) :
    w ≤ 3250*p/(p+a^2) := by
  have q := Nat.mul_le_mul_right p le
  have r : 0 < a^2 := Nat.pow_pos pos
  apply (Nat.le_div_iff_mul_le (show 0 < p+a^2 by omega)).mpr
  rw [Nat.mul_add]
  rw [Nat.sub_mul] at h
  omega
theorem twoStage (w s c k : Nat)
    (pos : 0 < gap s c k)
    (le : w ≤ 3250)
    (h : w*(gap s c k)^2 ≤ (3250-w)*energy s c) :
    w ≤ upper s c k := ratio w _ _ pos le h
theorem relax (w x y p q : Nat) (le : w ≤ 3250)
    (large : 0 < y) (a : y ≤ x) (b : p ≤ q)
    (h : w*x^2 ≤ (3250-w)*p) :
    w ≤ 3250*q/(q+y^2) := by
  have s := Nat.mul_le_mul_left w (Nat.mul_le_mul a a)
  have t := Nat.mul_le_mul_left (3250-w) b
  rw [Nat.pow_two] at h
  exact ratio _ _ _ large le (by rw [Nat.pow_two]; omega)
end S687
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S688
def energy (s c : Nat) := 64*(3250*(s+3*c)-(s+c)^2)
def gap (s c k : Nat) := 3250*(57-k)-57*(s+c)
def upper (s c k : Nat) :=
  3250*energy s c/(energy s c+(gap s c k)^2)
def choose (s : Nat) := if s ≤ 1833 then 7 else if s ≤ 1876 then 8
  else if s ≤ 2049 then 7 else 6
def budget (s k : Nat) :=
  min s (min ((4114-s)/k) (6*(2057-s)/(k-3)))
def valid (s : Nat) : Bool :=
  let k := choose s
  let c := upper s 0 k
  decide (6 ≤ k ∧ k ≤ 8 ∧ 0 < gap s c k ∧ 2*s+2*c ≤ 9750 ∧
    budget s k + upper s c k < 600)
theorem scan : ∀ i : Fin 2058, valid i.val = true := by decide +kernel
theorem tail (s b k j : Nat) (bnd : b ≤ 2057) (lo : 6 ≤ k)
    (support : j ≤ s) (degree : s+k*j ≤ 2*b)
    (surplus : j*(k-3) ≤ 6*(b-s)) : j ≤ budget s k := by
  unfold budget
  have a : j ≤ (4114-s)/k := by
    apply (Nat.le_div_iff_mul_le (show 0 < k by omega)).mpr
    rw [Nat.mul_comm]
    omega
  have c : j ≤ 6*(2057-s)/(k-3) := by
    apply (Nat.le_div_iff_mul_le (show 0 < k-3 by omega)).mpr
    omega
  omega
theorem conclusion (s b : Nat) (inc : s ≤ b)
    (inputs : ∀ k : Nat, 6 ≤ k → k ≤ 8 →
      let c := upper s 0 k
      0 < gap s c k → 2*s+2*c ≤ 9750 →
      ∃ j, j ≤ s ∧ s+k*j ≤ 2*b ∧ j*(k-3) ≤ 6*(b-s) ∧
        600 ≤ j + upper s c k) : 2058 ≤ b := by
  apply Nat.le_of_not_gt
  intro bad
  have v : valid s = true := scan ⟨s,by omega⟩
  unfold valid at v
  obtain ⟨p,q,r,t,h⟩ := of_decide_eq_true v
  obtain ⟨j,x,y,z,m⟩ := inputs _ p q r t
  have e := tail s b _ j (by omega) p x y z
  exact (Nat.not_lt_of_le (Nat.le_trans m (Nat.add_le_add_right e _))) h
end S688
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S689
def price (c : Nat) := (if c = 0 then 0 else 12) + 2*(c-4)
theorem basic (u c : Nat) (clean : c=0 → 4 ≤ u) :
    12 ≤ 3*u + price c := by
  unfold price
  split <;> omega
theorem high (r u c : Nat) (charge : r ≤ 3*u+c)
    (rich : 22 ≤ r) : 24 ≤ 3*u+price c := by
  unfold price
  split <;> omega
theorem total (a d surplus : Nat)
    (s : a ≤ d) (pay : surplus ≤ 6*(d-a)) :
    12*a+2*surplus ≤ 12*d := by omega
theorem sumCost (s j P d a surplus : Nat)
    (h : 12*(s+j) ≤ 30*P+12*a+2*surplus)
    (e : a ≤ d) (q : surplus ≤ 6*(d-a)) :
    4*(s+j) ≤ 10*P+4*d := by
  have r := total a d surplus e q
  omega
end S689
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S690
theorem growth (s t : Nat) (h : s ≤ t) (l : t ≤ 1625) :
    s*(3250-s) ≤ t*(3250-t) := by
  have e := Nat.mul_le_mul_left (t-s) (show s+t ≤ 3250 by omega)
  have w := Nat.mul_le_mul_right s h
  have z := Nat.mul_le_mul_right t h
  have p := Nat.mul_le_mul_right 3250 h
  simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm s t] at e w z
  rw [Nat.mul_sub,Nat.mul_sub t 3250 t]
  omega
theorem cutoff (t : Nat) (small : t ≤ 1227)
    (e : 186*(73*3250-115*t)^2 ≤ 225*3064*(t*(3250-t))) : False := by
  have a := growth t 1227 small (by decide)
  have b : 73*3250-115*1227 ≤ 73*3250-115*t := by omega
  have c := Nat.mul_le_mul b b
  rw [Nat.pow_two] at e
  omega
theorem endpoint (s j : Nat)
    (peel : s ≤ 1041 → ∃ x r : Nat,
      (186 ≤ x → 186*(73*3250-115*(s+186))^2 ≤
        225*3064*((s+186)*(3250-(s+186)))) ∧
        1227 ≤ r ∧ r ≤ s+x+j) : 1042 ≤ s+j := by
  by_cases a : s ≤ 1041
  · obtain ⟨x,r,u,v,w⟩ := peel a
    by_cases b : 186 ≤ x
    · exact (cutoff _ (by omega) (u b)).elim
    · omega
  · omega
theorem copies (s j P d : Nat)
    (a : 1042 ≤ s+j) (p : 4*(s+j) ≤ 10*P+4*d) :
    2084 ≤ 5*P+2*d ∧ (d=0 → 417 ≤ P) := by omega
end S690
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S691
def off : List (Bool × Nat) → Nat
 | [] => 0
 | (b,_)::r => (if b then 0 else 1)+off r
def cost : List (Bool × Nat) → Nat
 | [] => 0
 | (_,v)::r => v+cost r
def ok (g k : Nat) (p : Bool × Nat) := if p.1 then g ≤ k+p.2 else k ≤ p.2
theorem charge (g k : Nat) (r : List (Bool × Nat))
    (a : ∀ p ∈ r, ok g k p) :
    off r ≤ r.length ∧ off r*k+(r.length-off r)*(g-k) ≤ cost r := by
  induction r with
  | nil => simp [off,cost]
  | cons x r ih =>
    have j := ih (fun p h => a p (by simp [h]))
    have b := a x (by simp)
    obtain ⟨f,v⟩ := x
    cases f <;> simp only [off,cost,ok,List.length_cons,Bool.false_eq_true,
      if_false,if_true,Nat.add_mul,Nat.one_mul] at b ⊢
    · rw [show r.length+1-(1+off r)=r.length-off r by omega]
      omega
    · rw [Nat.zero_add, show r.length+1-off r=r.length-off r+1 by omega, Nat.add_mul,
        Nat.one_mul]
      omega
theorem light (g k l a t : Nat) (s : a < g) (q : a < l)
    (p : 2*k ≤ g) (h : k+a*k+(g-1-a)*(g-k) ≤ 2*t) :
    g*k+(g-l)*(g-2*k) ≤ 2*t := by
  have m := Nat.mul_le_mul_right (g-2*k) (show g-l ≤ g-1-a by omega)
  have u : g=(a+1)+(g-1-a) := by omega
  have v : g-k=k+(g-2*k) := by omega
  rw [v,Nat.mul_add] at h
  have e := congrArg (fun n : Nat => n*k) u
  simp only [Nat.add_mul, Nat.one_mul] at e
  omega
end S691
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S692
def kBudget (g L a t : Nat) := a < L ∧ L + a*L+(g-1-a)*(g-L) ≤ 2*t
theorem heavy (g L a t : Nat) (g0 : 2 ≤ g) (sa : a < g)
    (p : kBudget g L a t) (thin : 4*t < g*g) :
    g < 2*L ∧ g*(g-1) ≤ 2*t+(g-2)*L := by
  obtain ⟨q,r⟩ := p
  have e : g*(g-1) + g = g*g := by
    rw [← Nat.mul_succ]; congr 1; omega
  have u : (g-2)*L+2*L=g*L := by rw [← Nat.add_mul]; congr 1; omega
  by_cases h : 2*L ≤ g
  · have b := Nat.mul_le_mul_right (g-2*L) (show g-L ≤ g-1-a by omega)
    have z := congrArg (fun n : Nat => n*L) (show g=(a+1)+(g-1-a) by omega)
    simp only [Nat.add_mul,Nat.one_mul] at z
    rw [show g-L=L+(g-2*L) by omega, Nat.mul_add] at r
    have w := Nat.mul_le_mul_right (g-2*L) (show g ≤ 2*(g-L) by omega)
    rw [Nat.mul_sub, Nat.mul_left_comm g 2 L, Nat.mul_assoc] at w
    have y := Nat.mul_le_mul_left g h
    rw [Nat.mul_left_comm] at y
    omega
  · refine ⟨by omega, ?_⟩
    have b := Nat.mul_le_mul_left a (show g-L ≤ L by omega)
    have v := congrArg (fun n : Nat => n*(g-L)) (show g-1=a+(g-1-a) by omega)
    simp only [Nat.add_mul] at v
    have w := Nat.mul_le_mul_left (g-1) (show g ≤ L+(g-L) by omega)
    rw [Nat.mul_add,Nat.mul_comm _ g] at w
    have y : (g-1)*L+L=g*L := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
end S692
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S693
def fee (g u : Nat) :=
  if 4*u < g*g then (g*(g-1)+(g-3)-2*u)/(g-2) else 0
def cap (m : Nat) : Nat → Nat
 | 0 => 820
 | i+1 => let u := cap m i
          u - max m (fee (58-i) u)
theorem cost (g t u L : Nat) (p : 3 ≤ g) (h : t ≤ u)
    (e : 4*t < g*g → g*(g-1) ≤ 2*t+(g-2)*L) :
    fee g u ≤ L := by
  unfold fee
  split
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < g-2)).mpr
    rw [Nat.succ_mul L,Nat.mul_comm L]
    have k := e (by omega)
    omega
  · omega
def Run (t L : Nat → Nat) : Prop :=
  t 0 ≤ 820 ∧ 0 < L 28 ∧ L 28 ≤ t 28 ∧
  (∀ i, i < 28 → t (i+1)+L i = t i ∧ L 28 ≤ L i) ∧
  (∀ i, i ≤ 28 → let g := 58-i
                 4*t i < g*g → g*(g-1) ≤ 2*t i+(g-2)*L i)
theorem track (t L : Nat → Nat) (r : Run t L) (m : Nat) (b : m ≤ L 28)
    (i : Nat) (h : i ≤ 28) : t i ≤ cap m i := by
  induction i with
  | zero => exact r.1
  | succ i ih =>
    have u := ih (by omega)
    obtain ⟨a,c⟩ := r.2.2.2.1 i (by omega)
    have q := cost (58-i) _ _ _ (by omega) u (r.2.2.2.2 i (by omega))
    rw [cap]
    omega
theorem cert : ∀ m : Fin 29, cap m.val 28 < m.val ∨
    m.val < fee 30 (cap m.val 28) := by decide +kernel
theorem stop (t L : Nat → Nat) (r : Run t L) : False := by
  have v := r.2.2.1
  have z : L 28 < 29 := by
    apply Nat.lt_of_not_ge
    intro h
    have y := track t L r 29 (by omega) 28 (by omega)
    have e : cap 29 28 < 29 := by decide +kernel
    omega
  have a := track t L r (L 28) (by omega) 28 (by omega)
  have d := cost 30 _ _ _ (by omega) a (r.2.2.2.2 28 (by omega))
  have w : cap (L 28) 28 < L 28 ∨ L 28 < fee 30 (cap (L 28) 28) :=
    cert ⟨_,z⟩
  omega
end S693
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S694
theorem appendSum (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x t ih => simp [ih, Nat.add_assoc]
def weight (f : Nat → Nat) (xs : List Nat) := (xs.map f).sum
theorem flatten (f : Nat → Nat) (sets : List (List Nat)) (n : Nat)
    (p : ∀ s ∈ sets, n ≤ weight f s) : sets.length*n ≤ weight f sets.flatten := by
  induction sets with
  | nil => simp [weight]
  | cons a t ih =>
    have x := p a (by simp)
    have y := ih (fun s h => p s (by simp [h]))
    simp only [weight,List.flatten_cons,List.map_append,appendSum,
      List.length_cons,Nat.succ_mul] at x y ⊢
    omega
theorem layer (f : Nat → Nat) (s : List Nat) (d : Nat)
    (h : ∀ x ∈ s, d ≤ f x) : s.length*d ≤ weight f s := by
  induction s with
  | nil => simp [weight]
  | cons x t ih =>
    have a := h x (by simp)
    have b := ih (fun y m => h y (by simp [m]))
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at b ⊢
    omega
theorem disjointBudget (f : Nat → Nat) (sets : List (List Nat))
    (core : List Nat) (a b c l total : Nat)
    (p : ∀ s ∈ sets, a ≤ weight f s) (q : ∀ x ∈ core, b ≤ f x)
    (r : c ≤ sets.length) (s : l ≤ core.length)
    (t : weight f (core ++ sets.flatten) ≤ total) :
    c*a+l*b ≤ total := by
  have u := Nat.le_trans (Nat.mul_le_mul_right a r) (flatten f sets a p)
  have v := Nat.le_trans (Nat.mul_le_mul_right b s) (layer f core b q)
  simp only [weight,List.map_append,appendSum] at u v t
  omega
theorem scan : ∀ d : Fin 27, 0 < d.val →
    870 ≤ 30*(31-d.val)+(1+d.val^2)*d.val := by decide +kernel
end S694
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S695
def evenUp (x : Nat) := 2*((x+1)/2)
theorem rounding (x y : Nat) (h : x ≤ y) (q : y%2=0) :
    evenUp x ≤ y := by unfold evenUp; omega
theorem blocks (xs : List Nat) (p : ∀ x ∈ xs, x%2 = 0) :
    xs.sum%2=0 := by
  induction xs with
  | nil => decide
  | cons a t ih =>
    have x := p a (by simp)
    have y := ih (fun j h => p j (by simp [h]))
    rw [List.sum_cons]
    omega
def need (d : Nat) := 29*evenUp (30-d)+(1+d^2)*evenUp d
theorem bound : ∀ d : Fin 28, 0 < d.val →
    822 ≤ need d.val ∧ (need d.val=822 → d.val=2 ∨ d.val=4) := by decide +kernel
theorem positive (B : Nat) (nz : 0 < B) (par : B%2=0)
    (cover : 0 < B → B ≤ 820 → ∃ d, 0 < d ∧ d ≤ 27 ∧ need d ≤ B) :
    822 ≤ B := by
  by_cases h : B ≤ 820
  · obtain ⟨d,p,q,r⟩ := cover nz h
    have x : 822 ≤ need d := (bound ⟨d,by omega⟩ p).1
    omega
  · omega
end S695
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S696
theorem position (k a i e pairs u : Nat)
    (odd : 57*k ≤ a+pairs)
    (paths : pairs+2*e+k ≤ k*k)
    (inter : i ≤ 2*e) (union : 1+a+k ≤ u+i) :
    1+59*k ≤ u+k*k := by omega
theorem gap : ∀ n : Fin 30, let k := 2*n.val
    (0 < k → k < 58 → 115+k*k ≤ 1+59*k) ∧
    (2 < k → k < 58 → 169+k*k ≤ 1+59*k) ∧
    (4 ≤ k → k < 56 → 221+k*k ≤ 1+59*k) ∧
    (6 ≤ k → k < 54 → 319+k*k ≤ 1+59*k) ∧
    (8 ≤ k → k ≤ 18 → 409+k*k ≤ 1+59*k) := by decide +kernel
theorem alternatives (k u : Nat) (p : 0 < k) (q : k%2=0)
    (h : 1+59*k ≤ u+k*k) :
    (u < 115 → 58 ≤ k) ∧ (u < 169 → k=2 ∨ 58 ≤ k) ∧
    (u < 221 → k=2 ∨ 56 ≤ k) ∧ (u < 319 → k ≤ 4 ∨ 54 ≤ k) ∧
    (u < 409 → k ≤ 6 ∨ 18 < k) := by
  by_cases b : k < 58
  · have a := gap ⟨k/2, by omega⟩
    dsimp only at a
    rw [show 2*(k/2)=k by omega] at a
    omega
  · omega
end S696
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S697
theorem external (q h : Nat) (two : 2*h+q ≤ q*q)
    (small : q ≤ 2 → h=0) (touch : q ≠ 1) :
    h+2*q ≤ q*q := by
  by_cases b : q ≤ 2
  · have a := small b
    have c : q=0 ∨ q=2 := by omega
    rcases c with c|c <;> subst q <;> omega
  · have x := Nat.mul_le_mul_left q (show 3 ≤ q by omega)
    rw [Nat.mul_comm q 3] at x
    omega
theorem capacity (u B h i o q : Nat)
    (inside : 2*B ≤ i+2*h) (outside : h+q ≤ o)
    (pairs : i+o+58*u = u*u+q) :
    2*B+58*u ≤ u*u+h := by omega
theorem scan : ∀ u : Fin 116, 102 ≤ u.val →
    u.val*u.val+3450+20 < 146*u.val := by decide +kernel
theorem dense (u B h P m : Nat) (lo : 102 ≤ u) (inner : u ≤ P+m) (rows : B ≤ 30*P+m)
    (deg : 58*u ≤ 2*B) (pos : 2*B+58*u ≤ u*u+h)
    (paid : 30*u+h ≤ 30*(P+m)+m) : 116 ≤ P+m := by
  by_cases b : u < 116
  · have a : u*u+3450+20 < 146*u := scan ⟨u,b⟩ lo
    omega
  · omega
theorem oneLight (B h P m : Nat) (deg : 6614 ≤ 2*B)
    (pos : 2*B+58*115 ≤ 115*115+h)
    (paid : 3432+h ≤ 30*(P+m)+m)
    (rows : B ≤ 30*P+m) : 116 ≤ P+m := by omega
end S697
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S698
def charge (k j : Nat) := if k ≤ j+1 then 12 else if k ≤ j+3 then 6
                          else if k ≤ j+5 then 4 else 3
theorem price (k j t : Nat) (pos : 0 < t) (h : k+1 ≤ j+2*t) :
    12 ≤ (charge k j)*t := by
  unfold charge
  split
  · omega
  · split
    · omega
    · split <;> omega
def loadAt (k a b c d : Nat) :=
  charge k 0*a + charge k 1*b + charge k 2*c + charge k 3*d
theorem localCost (k a b c d : Nat)
    (cnt : a+b+c+d=k) (size : k ≤ 10)
    (three : k=3 → c+d ≤ 1)
    (four : k=4 → d ≤ 1)
    (six : k=6 → d ≤ 3)
    (eight : k=8 → d ≤ 6) :
    loadAt k a b c d ≤ 30 := by
  have v : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 := by omega
  rcases v with v|v|v|v|v|v|v|v|v|v|v <;> subst v <;>
    simp [loadAt,charge] at * <;> omega
theorem volume (u w z P : Nat) (cap : 12*u ≤ 30*P+12*w+12*z)
    (margin : 290+w ≤ u) : 116 ≤ P+z := by omega
end S698
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S699
theorem leaves (w q lost h : Nat) (size : 2 ≤ w) (lo : 54 ≤ q)
    (small : w ≤ 5) (pair : 2*lost ≤ (w-1)*(w-2))
    (cover : 2*q ≤ h+2*lost+1) : 95 ≤ h := by
  have p := Nat.mul_le_mul (show w-1 ≤ 4 by omega) (show w-2 ≤ 3 by omega)
  omega
theorem cycle (l h t P m : Nat) (size : 270 ≤ l+h)
    (outside : 4*l+9*h+t ≤ 10*P+9*m)
    (inside : 2*l ≤ 6*t+2*m) : 116 ≤ P+m := by omega
theorem small (u h P m : Nat)
    (size : 115 ≤ u) (heavy : 114 ≤ h) (l : h < u)
    (simple : 4*u+6*h ≤ 10*(P+m))
    (one : u=115 → 116 ≤ P+m)
    (two : u=116 → h=114 → 4*u+6*h+4 ≤ 10*(P+m)) :
    116 ≤ P+m := by omega
theorem tail (u w P m : Nat)
    (u0 : 319 ≤ u) (p : u ≤ 10*P+m)
    (cut : u ≤ 408 → w ≤ 8)
    (moment : 101 ≤ w → 6*101*40 ≤ 101*100+12*u)
    (q : 12*u ≤ 30*P+12*w+12*m) : 116 ≤ P+m := by omega
theorem partition (u P m : Nat)
    (a : u ≤ 164 → 116 ≤ P+m)
    (b : 165 ≤ u → u ≤ 220 → 4*u+6*105 ≤ 10*(P+m))
    (c : 221 ≤ u → u ≤ 287 → 4*u+5*95 ≤ 10*(P+m) ∨ 116 ≤ P+m)
    (d : 288 ≤ u → u ≤ 318 → 4*u ≤ 10*(P+m))
    (e : 319 ≤ u → 116 ≤ P+m) : 116 ≤ P+m := by omega
end S699
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S700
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
def Outcome (P d m b B loss : Nat) : Prop :=
  b+loss=30*P+d ∧ 822 ≤ b ∧ 822+loss ≤ 30*P+d ∧
  (B=0 → 2058 ≤ b ∧ 4116+m ≤ 30*P+2*d ∧ 2084 ≤ 5*P+2*d) ∧
  (0 < B → 822 ≤ B ∧ 822 ≤ 30*P+m ∧ (m ≤ 4 → 116 ≤ P+m))
theorem join (s : List Table) (P : Nat) (cp : tot s Table.p=30*P)
    (binary : 0 < tot s oddE → 822 ≤ tot s oddE)
    (spectral : tot s oddE=0 → 2058 ≤ tot s bad ∧ 2084 ≤ 5*P+2*tot s paid)
    (quiet : 0 < tot s oddE → tot s oddFix ≤ 4 → 116 ≤ P+tot s oddFix) :
    Outcome P (tot s paid) (tot s oddFix) (tot s bad) (tot s oddE) (tot s loss) := by
  have h := aggregate s
  unfold Outcome
  omega
theorem consequences (P d m b B l : Nat) (res : Outcome P d m b B l) :
    (m=0 → d=0 → 116 ≤ P) ∧
    (m ≤ 821 → d ≤ 2057 → 0 < P) ∧
    (P=0 → 822 ≤ m ∨ 2058 ≤ d) ∧
    (m=0 → 2084 ≤ 5*P+2*d ∨ 116 ≤ P) := by
  unfold Outcome at res
  omega
theorem frontier (P d m b B l : Nat) (res : Outcome P d m b B l)
    (small : 30*P+d=822) 
    (nested : m ≤ d) (raw : B ≤ b ∧ B ≤ 30*P+m) :
    B=822 ∧ b=822 ∧ l=0 ∧ m=d ∧ P ≤ 27 ∧ 12 ≤ m := by
  unfold Outcome at res
  omega
end S700
namespace Bridge
open S700
def Running (B : Nat) := ∃ t L : Nat → Nat,
  t 0 = B ∧ 0 < L 28 ∧ L 28 ≤ t 28 ∧
  (∀ i, i < 28 → t (i+1)+L i=t i ∧ L 28 ≤ L i) ∧
  (∀ i, i ≤ 28 → let g := 58-i
                 ∃ xs : List (Bool × Nat), xs.length=g-1 ∧ S691.off xs < L i ∧
                   L i+S691.cost xs ≤ 2*t i ∧ ∀ x ∈ xs, S691.ok g (L i) x)
def Binary (B : Nat) := B%2=0 ∧
  (0 < B → B ≤ 820 → Running B ∨ ∃ j, 0 < j ∧ j ≤ 27 ∧ S695.need j ≤ B)
theorem oddBound (B : Nat) (pack : Binary B) (nz : 0 < B) : 822 ≤ B := by
  apply S695.positive _ nz pack.1
  intro p q
  rcases pack.2 p q with h|h
  · obtain ⟨t,L,z,a,b,c,e⟩ := h
    exfalso
    apply S693.stop t L
    refine ⟨by omega,a,b,c,?_⟩
    intro i ih
    dsimp only
    intro thin
    obtain ⟨xs,l,m,n,w⟩ := e i ih
    have x := S691.charge _ _ _ w
    rw [l] at x
    exact (S692.heavy (58-i) (L i) (S691.off xs) (t i)
      (by omega) (by omega) ⟨m,by omega⟩ thin).2
  · exact h
open S688
def EvenBudget (b P d : Nat) := ∃ s j a v : Nat,
  s ≤ b ∧ (∀ k : Nat, 6 ≤ k → k ≤ 8 →
    let c := upper s 0 k
    0 < gap s c k → 2*s+2*c ≤ 9750 →
    ∃ z, z ≤ s ∧ s+k*z ≤ 2*b ∧ z*(k-3) ≤ 6*(b-s) ∧ 600 ≤ z+upper s c k) ∧
  (s ≤ 1041 → ∃ x r : Nat,
    (186 ≤ x → 186*(73*3250-115*(s+186))^2 ≤ 225*3064*((s+186)*(3250-(s+186)))) ∧
    1227 ≤ r ∧ r ≤ s+x+j) ∧
  12*(s+j) ≤ 30*P+12*a+2*v ∧ a ≤ d ∧ v ≤ 6*(d-a)
theorem evenBound (b P d : Nat) (pack : EvenBudget b P d) :
    2058 ≤ b ∧ 2084 ≤ 5*P+2*d := by
  obtain ⟨s,j,a,v,x,y,z,p,q,r⟩ := pack
  exact ⟨S688.conclusion s b x y,
    (S690.copies s j P d (S690.endpoint s j z) (S689.sumCost s j P d a v p q r)).1⟩
def Quiet (B P m : Nat) := ∃ u w : Nat,
  102 ≤ u ∧ u ≤ 10*P+m ∧
  (u ≤ 164 →
    (∃ h, u ≤ P+m ∧ 58*u ≤ 2*B ∧ 2*B+58*u ≤ u*u+h ∧ 30*u+h ≤ 30*(P+m)+m) ∨
    (∃ r, 115 ≤ u ∧ 114 ≤ r ∧ r < u ∧ 4*u+6*r ≤ 10*(P+m) ∧
      (u=115 → ∃ h, 6614 ≤ 2*B ∧ 2*B+58*115 ≤ 115*115+h ∧ 3432+h ≤ 30*(P+m)+m) ∧
      (u=116 → r=114 → 4*u+6*r+4 ≤ 10*(P+m)))) ∧
  (165 ≤ u → u ≤ 220 → 4*u+6*105 ≤ 10*(P+m)) ∧
  (221 ≤ u → u ≤ 287 → 4*u+5*95 ≤ 10*(P+m) ∨
    (265 ≤ u ∧ 4*u+5*45 ≤ 10*(P+m)) ∨
    ∃ l h t, 270 ≤ l+h ∧ 4*l+9*h+t ≤ 10*P+9*m ∧ 2*l ≤ 6*t+2*m) ∧
  (288 ≤ u → u ≤ 318 → 4*u ≤ 10*(P+m)) ∧
  (319 ≤ u → (u ≤ 408 → w ≤ 8) ∧ (101 ≤ w → 6*101*40 ≤ 101*100+12*u) ∧
    12*u ≤ 30*P+12*w+12*m)
theorem quietBound (B P m : Nat) (rows : B ≤ 30*P+m) (pack : Quiet B P m) :
    116 ≤ P+m := by
  obtain ⟨u,w,a,b,c,d,e,f,g⟩ := pack
  refine S699.partition u P m ?_ d ?_ f ?_
  · intro small
    rcases c small with ⟨h,i,j,k,l⟩|⟨r,i,j,k,l,o,p⟩
    · exact S697.dense u B h P m a i rows j k l
    · apply S699.small u r P m i j k l _ p
      intro u0
      obtain ⟨h,y,z,t⟩ := o u0
      exact S697.oneLight B h P m y z t rows
  · intro x y
    rcases e x y with t|⟨i,j⟩|⟨l,h,t,i,j,k⟩
    · exact .inl t
    · omega
    · exact .inr (S699.cycle l h t P m i j k)
  · intro x
    obtain ⟨i,j,k⟩ := g x
    exact S699.tail u w P m x b i j k
def Inputs (s : List Table) (P : Nat) :=
  tot s Table.p=30*P ∧ Binary (tot s oddE) ∧
  (tot s oddE=0 → EvenBudget (tot s bad) P (tot s paid)) ∧
  (0 < tot s oddE → tot s oddFix ≤ 4 → Quiet (tot s oddE) P (tot s oddFix))
theorem combined (s : List Table) (P : Nat) (pack : Inputs s P) :
    Outcome P (tot s paid) (tot s oddFix) (tot s bad) (tot s oddE) (tot s loss) := by
  obtain ⟨cp,b,e,q⟩ := pack
  refine S700.join s P cp (oddBound _ b) (fun h => evenBound _ _ _ (e h)) ?_
  intro p m
  have r := (aggregate s).2.2.1
  rw [cp] at r
  exact quietBound _ _ _ r (q p m)
theorem positive (s : List Table) (P : Nat) (pack : Inputs s P)
    (o : tot s oddFix ≤ 821) (p : tot s paid ≤ 2057) : 0 < P :=
  (consequences _ _ _ _ _ _ (combined s P pack)).2.1 o p
theorem balanced (s : List Table) (P : Nat) (pack : Inputs s P)
    (p : tot s paid=0) : 116 ≤ P := by
  have q : tot s oddFix ≤ tot s paid := by
    clear p pack
    induction s with
    | nil => simp [tot]
    | cons a t ih =>
      simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
      apply Nat.add_le_add _ ih
      unfold oddFix paid
      split <;> split <;> omega
  exact (consequences _ _ _ _ _ _ (combined s P pack)).1 (by omega) p
#print axioms oddBound
#print axioms evenBound
#print axioms quietBound
#print axioms combined
#print axioms positive
#print axioms balanced
end Bridge

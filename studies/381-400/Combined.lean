import Std

namespace Study391

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 5000
def table : List Nat := [93,93,93,93,93,92,92,92,92,91,91,90,90,89,89,88,88,87,86,85,84,83,82,81,80,79,77,76,74,72,71,69,67,64,62,60,57,55,52,50,47,44,41,38,35,32,28,25,22,20,17,14,12,10,8,6,5,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def check (i : Nat) :=
  let N := 128
  let t := N^3-i^3
  let q := N^165
  let f := q+55*(N-i)*(N^2-i^2)*t^54
  decide (f^16 ≤ 2^(table[i]?.getD 0)*q^16)

theorem quadrature : (List.range 128).all check=true ∧ table.length=128 ∧
    table.sum=3685 := by decide +kernel
theorem bound : 89376*3685 < 160816*(128*16) := by decide
theorem entries : 57*56*56/2=89376 := by decide
end Study391

namespace Study392

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 5000
def table : List Nat := [93,93,93,92,92,92,92,92,91,91,91,90,90,89,89,89,88,87,87,86,85,85,84,83,82,81,80,79,77,76,75,73,72,70,69,67,65,63,61,59,57,54,52,50,47,44,42,39,36,34,31,28,25,23,20,18,15,13,11,9,8,6,5,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def check (i : Nat) :=
  let N := 128
  let t := N^3-i^3
  let q := N^121
  let f := q+(N-i)*t^38*(46*(N^2-i^2)*N^4+8*t^2)
  decide (f^16 ≤ 2^(table[i]?.getD 0)*q^16)

theorem quadrature : (List.range 128).all check=true ∧ table.length=128 ∧
    table.sum=4034 := by decide +kernel
theorem bound : 63168*4034 < 124424*(128*16) := by decide
theorem entries : 48*47*56/2=63168 := by decide
end Study392

namespace Study393

set_option maxRecDepth 20000
set_option exponentiation.threshold 3000000
set_option maxHeartbeats 10000000
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem names : fac 3250 < 2^33234 ∧ (fac 57)^3250 < 2^827078 := by decide +kernel

theorem coords : 3250*(57*56*55/6)=95095000 ∧ 124424+33234+827078=984736 := by decide

theorem gap (rank dim : Nat) (lo : 46623≤rank) (de : dim=2446080+rank) :
    984736+1507967≤dim ∧ 160816+33234+827078+1471575≤dim := by omega

theorem scaled (r f : Nat) (up : r<2^984736) (lo : 2^2492703≤f) :
    r*2^1507967<f := by
  have t := Nat.mul_lt_mul_of_pos_right up (show 0<2^1507967 by exact Nat.pow_pos (by decide))
  rw [← Nat.pow_add] at t
  exact Nat.lt_of_lt_of_le t lo
end Study393

namespace Study394

set_option exponentiation.threshold 100000
set_option maxRecDepth 4000
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => falling n k*(n-k)

theorem labels : falling 3250 246*(falling 57 57)^246 < 2^65460 := by decide +kernel

theorem projection (top rest : Nat) (mass : 2492703≤top+rest+3080)
    (ordered : 244*rest ≤ 3004*top) : 190109≤top+3080 := by omega

theorem gap (rank log : Nat) (r : 190109≤rank) (upper : log≤124424+65460) :
    log+225≤rank := by omega

theorem roundUp : 187028*3248<244*2489623 ∧ 244*2489623≤187029*3248 := by decide
end Study394

namespace Study395

set_option exponentiation.threshold 1000000
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem repeatBudget : (3250*fac 57)^2073 < 2^551733 := by decide +kernel

theorem gap (d k r : Nat) (lo : 2492703≤d) (ker : k≤1177*1540)
    (rank : d=r+k) : 680123≤r ∧ 3250+124424+551733+716≤r := by omega

theorem failures (agree disagree : Nat) (total : agree+disagree=3250)
    (no : agree<2073) : 1178≤disagree := by omega
end Study395

namespace Study396

set_option exponentiation.threshold 40000
def ball : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | d+1, r+1 => ball d (r+1)+ball d r

theorem volume (k d r : Nat) (pos : 0<k) : ball d r * k^d ≤ k^r*(k+1)^d := by
  induction d generalizing r with
  | zero => simp [ball]; exact Nat.pow_pos pos
  | succ d ih =>
    cases r with
    | zero =>
      simp only [ball,Nat.one_mul,Nat.pow_zero]
      exact Nat.pow_le_pow_left (by omega) _
    | succ r =>
      have h := Nat.add_le_add (Nat.mul_le_mul_right k (ih (r+1)))
        (Nat.mul_le_mul_right k (ih r))
      rw [← Nat.add_mul,← Nat.add_mul] at h
      simp only [ball,Nat.pow_succ,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
        Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
      exact h

theorem powers : 6^10000 < 2^25850 ∧ 7^10000 < 2^2224*6^10000 := by decide +kernel
theorem budget : 57≤2^6 ∧ (984736+6+235)*10000+25850*368800<7776*2492703 := by decide

theorem pivot (errors least : Nat) (bound : errors≤7007200)
    (occ : 57*least≤3*errors) : least≤368800 := by omega
end Study396

namespace Study397

set_option exponentiation.threshold 1000000
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem counts : (3250*fac 57)^2250<2^598842 ∧
    24^10000<2^45850 ∧ 25^10000<2^589*24^10000 := by decide +kernel

theorem errors (sum least : Nat) (l : sum≤703000) (occ : 57*least≤3*sum) :
    least≤37000 := by omega
theorem budget (dim : Nat) (lo : 2492703≤dim+1000*1540) :
    (3250+6+124424+598842+421)*10000+45850*37000<9411*dim := by omega

theorem spread (total high : Nat)
    (peel : high≤1000 → total≤2250*312) (far : 703001≤total) : 1001≤high := by
  by_cases h : high≤1000
  · have := peel h
    omega
  · omega
end Study397

namespace Study398

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def paths : Nat → Nat → Nat
  | 0,s => if s=0 then 1 else 0
  | j+1,s => s*paths j (s-1)+(29260-s)*paths j (s+1)

def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => choose n j * (n-j)/(j+1)

def E8 := 240*choose 57 6+70*choose 57 7+35*choose 57 8
def moment (j : Nat) := paths j 0+395010*paths j 4+41871060*paths j 6+E8*paths j 8

theorem bound (v e : Nat) (a : 2*e≤24) (b : v+7≤e+1) : v≤6 := by omega
theorem families : E8=85050590625 ∧ 7*20/2=70 ∧ 70/2=35 := by decide
theorem moments : moment 0=1 ∧ moment 2=29260 ∧ moment 4=2577864520 ∧
    moment 6=379928142969760 ∧ moment 8=78685531126358907520 := by decide +kernel
end Study398

namespace Study399

def W : Nat := 11453686699343621362260831200000
def top : Nat := 3592378870984655303010089925
def raw (k : Nat) := 5535660953310418668534539600000*118^k+
    4532139545681748132121350183771*120^k+
    383278959940138814134463426304*370^k+
    999014861540331092167467900000*372^k+
    3592378870984655303010089925*760^k
theorem law : raw 0=W ∧ raw 2=W*29260 ∧ raw 4=W*2577864520 ∧
  raw 6=W*379928142969760 ∧ raw 8=W*78685531126358907520 ∧ W<3250*top := by decide +kernel

def a := 152288
def b := 1954810936
def mean := 19232123859562890816
theorem expansion : 78685531126358907520+(a*a+2*b)*2577864520+b*b=
    mean+2*a*379928142969760+2*a*b*29260 := by decide
theorem tail (y : Nat) (h : 762^2≤y) : 250677152200+a*y≤y*y+b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [a,b,Nat.add_mul,Nat.mul_add,Nat.reducePow]
  omega
theorem margin : 200*3250*mean < 199*250677152200^2 := by decide
theorem window (n : Nat) (u : 29260<2*n+762) (l : 2*n<29260+762) :
    14250≤n ∧ n≤15010 := by omega
end Study399

namespace Study400

theorem disjoint (t covered : Nat) (few : t≤8) (cap : covered≤3*t)
    (full : 56≤covered) : False := by omega

theorem fiber {X Y Z : Type} (f : X → Y) (g : X → Z)
    (prod : ∀ x y, ∃ t, f t=f x ∧ g t=g y)
    (x : X) (v : Z) : (∃ y, g y=v) ↔ ∃ t, f t=f x ∧ g t=v := by
  constructor
  · rintro ⟨y,rfl⟩
    exact prod x y
  · rintro ⟨t,_,a⟩
    exact ⟨t,a⟩

theorem dimensions (dim fiberDim punct : Nat) (lo : 2492703≤dim)
    (pin : dim=fiberDim+1540) (lost : fiberDim≤punct+1000*1540) :
    2491163≤fiberDim ∧ 951163≤punct ∧ 2491155+8≤fiberDim := by omega

theorem full (d r e : Nat) (lo : 2491163≤d) (hits : 57*r≤3*e) (near : e<7000000) :
    r≤368421 ∧ (984736+6+18)*10000+25850*r < 7776*d := by omega
theorem puncture (d r e : Nat) (lo : 951163≤d) (hits : 57*r≤3*e)
    (near : e<684001) :
    r≤36000 ∧ (3250+124424+598842+6+3557)*10000+45850*r < 9411*d := by omega

-- The second bad event may be relaxed to the same 2^-18 bound.
theorem simultaneous (total balanced first second good : Nat)
    (ok : total<200*balanced) (a : 262144*first≤total) (b : 262144*second≤total)
    (union : balanced≤good+first+second) :
    total<201*good ∧ total<256*good := by omega

theorem many (good total lower : Nat) (mass : 256*lower≤total)
    (prob : total<256*good) : lower≤good := by omega
end Study400

namespace Joint400
set_option exponentiation.threshold 1000000

theorem powerTest (x y : Nat) (h : x^10000≤y^10000) : x≤y := by
  apply Nat.le_of_not_gt
  intro n
  have q := Nat.pow_lt_pow_left n (show 10000≠0 by decide)
  exact (Nat.not_lt.mpr h) q

-- Integer version of the exponential tail. No logarithms are assumed.
theorem tail (k d r a b L : Nat) (pos : 0<k)
    (first : k^10000≤2^a) (second : (k+1)^10000≤2^b*k^10000)
    (budget : L*10000+a*r+b*d≤d*10000) :
    2^L*Study396.ball d r ≤ 2^d := by
  have bound : 2^L*(k^r*(k+1)^d) ≤ 2^d*k^d := by
    apply powerTest
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
      ← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
    rw [Nat.mul_comm r 10000,Nat.mul_comm d 10000,Nat.pow_mul k 10000 r,
      Nat.pow_mul (k+1) 10000 d,Nat.pow_mul k 10000 d]
    have u := Nat.mul_le_mul (Nat.pow_le_pow_left first r) (Nat.pow_le_pow_left second d)
    apply Nat.le_trans (Nat.mul_le_mul_left _ u)
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.mul_assoc,← Nat.mul_assoc,
        ← Nat.pow_add,← Nat.pow_add]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_comm 10000 d]
    exact budget
  refine Nat.le_of_mul_le_mul_right (c := k^d) ?_ (Nat.pow_pos pos)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Study396.volume k d r pos)) bound

theorem allRoots (d r e : Nat) (lo : 2491163≤d)
    (occ : 57*r≤3*e) (near : e<7000000) :
    2^(984736+6+18) * Study396.ball d r ≤ 2^d := by
  have h := (Study400.full d r e lo occ near).2
  exact tail 6 d r 25850 2224 _ (by decide) (Nat.le_of_lt Study396.powers.1)
    (Nat.le_of_lt Study396.powers.2) (by omega)

theorem survivors (d r e : Nat) (lo : 951163≤d)
    (occ : 57*r≤3*e) (near : e<684001) :
    2^(3250+124424+598842+6+3557) * Study396.ball d r ≤ 2^d := by
  have h := (Study400.puncture d r e lo occ near).2
  exact tail 24 d r 45850 589 _ (by decide) (Nat.le_of_lt Study397.counts.2.1)
    (Nat.le_of_lt Study397.counts.2.2) (by omega)

-- Interpret a bound on union size, with all fractions cleared.
theorem rare (total bad L m vol d : Nat) (margin : 18≤m)
    (count : bad*2^d≤total*(2^L*vol))
    (ball : 2^(L+m)*vol≤2^d) : 262144*bad≤total := by
  have p : 2^18*(2^L*vol)≤2^d := by
    apply Nat.le_trans _ ball
    rw [←Nat.mul_assoc,←Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  refine Nat.le_of_mul_le_mul_right (c:=2^d) ?_ (Nat.pow_pos (by decide))
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ count)
  rw [←Nat.mul_assoc,Nat.mul_comm 262144 total,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ p

theorem count (total balanced first second good d p lower : Nat)
    (lo : 2491163≤d) (cut : 951163≤p) (size : 256*lower≤total)
    (mom : (total-balanced)*250677152200^2 ≤
        3250*19232123859562890816*total)
    (positive : 0<total)
    (U : first*2^d≤total*(2^(984736+6)*Study396.ball d 368421))
    (V : second*2^p≤total*(2^(3250+124424+598842+6)*Study396.ball p 36000))
    (union : balanced≤good+first+second) :
    total<201*good ∧ lower≤good := by
  have h : total<200*balanced := by
    simp only [Nat.reducePow,Nat.reduceMul] at mom
    omega
  have a := rare _ _ _ 18 _ _ (by decide) U
    (allRoots d 368421 6999999 lo (by decide) (by decide))
  have b := rare _ _ _ 3557 _ _ (by decide) V
    (survivors p 36000 684000 cut (by decide) (by decide))
  have j := Study400.simultaneous total balanced first second good h a b union
  exact ⟨j.1, Study400.many good total lower size j.2⟩

#print axioms allRoots
#print axioms survivors
#print axioms count
end Joint400

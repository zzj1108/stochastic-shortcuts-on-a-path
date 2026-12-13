import SlowThreshold
set_option autoImplicit false
namespace Shortcuts
private theorem identity (z w : Int) :
    4*((z+w+2)*(z+w+2)*w)-(28*w+20*z)*(4+(w+1)*(z-w)) =
    8*w*z+4*w*w+48*w-80*z+180-(16*w+20)*(z*z-2*w*w+9) := by
  have c8 (x : Int) : 8*x=x+x+x+x+x+x+x+x := by omega
  have r8 (x : Int) : x*8=x+x+x+x+x+x+x+x := by omega
  have c9 (x : Int) : 9*x=x+x+x+x+x+x+x+x+x := by omega
  have r9 (x : Int) : x*9=x+x+x+x+x+x+x+x+x := by omega
  have c16 (x : Int) : 16*x=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
  have r16 (x : Int) : x*16=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
  have c20 (x : Int) : 20*x=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
  have r20 (x : Int) : x*20=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
  have c28 (x : Int) : 28*x=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
  have r28 (x : Int) : x*28=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
  have c48 (x : Int) : 48*x=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
  have r48 (x : Int) : x*48=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
  have c80 (x : Int) : 80*x=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
  have r80 (x : Int) : x*80=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,c8,r8,c9,r9,c16,r16,c20,r20,c28,r28,c48,r48,c80,r80]
  intPoly

-- For every requested accuracy, give a single rational interval of width at
-- most 1/t that contains both n²p and the entire bracket for 28+20 sqrt(2).
-- The root bracket is certified by squaring its nonnegative rational endpoints.
theorem fast_limit (t i : Nat) (hi : 200000+200000*t≤i) :
    let s := Pell.orbit (21,15) i
    let z := s.1
    let w := s.2
    let l := (Pell.leftTail s).toNat
    let m := (Pell.halfSpan s).toNat
    let n := 2*(l+m+1)
    let D := 1+(l+1)*(m-l-1)
    0<w ∧ 0<z ∧ z*z≤2*(w*w) ∧ 2*(w*w)≤(z+1)*(z+1) ∧
    (28*w+20*z-100000)*(D : Int)≤(n*n : Nat)*w ∧
    (n*n : Nat)*w≤(28*w+20*z+100000)*(D : Int) ∧ (200000 : Int)*t≤w := by
  dsimp only
  let s := Pell.orbit (21,15) i
  let z := s.1;let w := s.2
  let l := (Pell.leftTail s).toNat;let m := (Pell.halfSpan s).toNat
  let n := 2*(l+m+1);let D := 1+(l+1)*(m-l-1)
  have pos := Pell.positive_orbit (21,15) (by decide) (by decide) i
  change 0<z ∧ 0<w at pos
  have parity := Pell.odd_orbit (21,15) (by decide) (by decide) i
  change z%2=1 ∧ w%2=1 at parity
  have cone := Pell.cone (s:=(21,15)) (by decide) (by decide) (by decide) (by decide) i
  change 4*w≤3*z ∧ z≤2*w ∧ 15+2*(i : Int)≤w at cone
  have norm := Pell.fast_norm i
  change z*z-2*(w*w) = -9 at norm
  have above : 2*(w*w)≤(z+1)*(z+1) := by rw [Int.add_mul,Int.mul_add,Int.mul_one,Int.one_mul];omega
  have zs : (m : Int)*2=z+1 := by dsimp [m,Pell.halfSpan,z] at *;omega
  have ws : (l : Int)*2=w-1 := by dsimp [l,Pell.leftTail,w] at *;omega
  have ns : (n : Int)=z+w+2 := by simp only [n,Int.natCast_mul,Int.natCast_add,Int.natCast_one];omega
  have delta : ((m-l-1 : Nat) : Int) = (m : Int)-(l : Int)-1 := by omega
  have ds : 4*(D : Int)=4+(w+1)*(z-w) := by
    have x : w+1=2*((l : Int)+1) := by omega
    have y : z-w=2*((m : Int)-l-1) := by omega
    rw [x,y];simp only [D,Int.natCast_add,Int.natCast_mul,Int.natCast_one,delta]
    clear x y delta ns ws zs above norm cone parity pos hi
    intPoly
  have id := identity z w
  rw [show z*z-2*w*w+9=0 by rw [Int.mul_assoc];omega,Int.mul_zero,Int.sub_zero,←ds,←ns] at id
  have eff : 4*(((n : Int)*n)*w-(28*w+20*z)*D) = 8*w*z+4*w*w+48*w-80*z+180 := by
    rw [Int.mul_sub,show 4*((28*w+20*z)*(D : Int))=(28*w+20*z)*(4*D) by ac_rfl];exact id
  have fast := (fast_scale i (by omega)).2
  change n*n≤256*D at fast
  have raw := Int.ofNat_le.mpr fast
  have N : (n : Int)*n≤256*(D : Int) := by simpa only [Int.natCast_mul] using raw
  have zz : z≤(n : Int) := by omega
  have ww : w≤(n : Int) := by omega
  have wn := Int.mul_le_mul_of_nonneg_right ww (by omega : 0≤z)
  have nz := Int.mul_le_mul_of_nonneg_left zz (by omega : 0≤(n : Int))
  have w2 := Int.mul_le_mul_of_nonneg_right ww (by omega : 0≤w)
  have nw := Int.mul_le_mul_of_nonneg_left ww (by omega : 0≤(n : Int))
  have lin := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int)≤n) (by omega : 0≤(n : Int))
  simp only [Int.mul_one] at lin
  have wz0 := Int.mul_nonneg (by omega : 0≤w) (by omega : 0≤z)
  have ww0 := Int.mul_nonneg (by omega : 0≤w) (by omega : 0≤w)
  have dp : (1 : Int)≤D := by dsimp [D];omega
  change 0<w ∧ 0<z ∧ z*z≤2*(w*w) ∧ 2*(w*w)≤(z+1)*(z+1) ∧
    (28*w+20*z-100000)*(D : Int)≤((n*n : Nat) : Int)*w ∧
    ((n*n : Nat) : Int)*w≤(28*w+20*z+100000)*(D : Int) ∧ (200000 : Int)*t≤w
  rw [Int.sub_mul,Int.add_mul (28*w+20*z) 100000,Int.natCast_mul]
  rw [Int.mul_assoc 8,Int.mul_assoc 4] at eff
  omega

#print axioms fast_limit
end Shortcuts


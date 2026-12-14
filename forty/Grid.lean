import Digits
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

abbrev Mat := Nat → Nat → Nat
variable {a b : Mat} {i j : Nat}
def Small (a : Mat) (k : Nat) := ∀ i j, i<40 → j<40 → a i j<k
theorem bp : B=2^15 := by decide
theorem cp : C=2^600 := by decide


theorem rowLt (h : ∀ j, j<40 → a i j<B) : row (a i)<C := pack_lt h
theorem gridAdd (a b : Mat) : grid (fun i j=>a i j+b i j)=grid a+grid b := by
  unfold grid row;simp only [pack_add]

theorem gridMul (a : Mat) (k : Nat) : grid (fun i j=>a i j*k)=grid a*k := by
  unfold grid row;simp only [pack_mul]

theorem gridConst (x : Nat) : grid (fun _ _=>x)=ones*x := by
  have h := gridMul (fun _ _=>1) x
  simp only [one_mul] at h
  have q : grid (fun _ _=>1)=ones := by
    unfold grid ones lanes units row
    rw [←pack_mul];simp
  rw [q] at h;exact h

theorem gridEq (h : ∀ i j, i<40 → j<40 → a i j=b i j) : grid a=grid b :=
  pack_congr fun i g=> pack_congr fun j t=> h i j g t

theorem gridSub (h : ∀ i j, i<40 → j<40 → b i j ≤ a i j) :
    grid a-grid b=grid (fun i j=>a i j-b i j) := by
  have e : grid (fun i j=>a i j-b i j)+grid b=grid a := by
    rw [←gridAdd];exact gridEq fun i j hi hj=> Nat.sub_add_cancel (h i j hi hj)
  exact Nat.sub_eq_of_eq_add e.symm

theorem rowAnd {f g : Nat → Nat} (u : ∀ i, i<40 → f i<B) (v : ∀ i, i<40 → g i<B) :
    (row f &&& row g)=row (fun i=>f i &&& g i) := by
  unfold row;rw [bp]
  exact pack_and (by rw [←bp];exact u) (by rw [←bp];exact v)

theorem gridAnd (u : Small a B) (v : Small b B) :
    (grid a &&& grid b)=grid (fun i j=>a i j &&& b i j) := by
  have t (c : Mat) (h : Small c B) (x : Nat) (g : x<40) : row (c x)<2^600 :=
    cp ▸ rowLt (a:=c) (i:=x) (fun j l=>h x j g l)
  unfold grid;rw [cp,pack_and (t a u) (t b v)]
  exact pack_congr fun x m=> rowAnd (fun j h=>u x j m h) (fun j h=>v x j m h)

theorem highBit (x : Nat) (h : x<B) :
    (x &&& 16384)=x/16384*16384 := by
  have b : x/16384<2 := by unfold B at h;omega
  rw [←Nat.mod_add_div (x &&& 16384) (2^14),Nat.and_mod_two_pow,Nat.and_div_two_pow]
  norm_num [Nat.and_one_is_mod,Nat.mod_eq_of_lt b,Nat.mul_comm]

theorem clamp (x y : Nat) (hx : x<16384) (hy : y<16384) :
    let z := x+16384-y
    (z &&& (z/16384*16383))≤x ∧ x-(z &&& (z/16384*16383))=min x y := by
  dsimp only
  rcases le_total x y with h|h
  · by_cases e : x=y
    · subst y;norm_num [show (16384 &&& 16383 : Nat)=0 by decide]
    · rw [show (x+16384-y)/16384=0 by omega,zero_mul,Nat.and_zero];omega
  · rw [show (x+16384-y)/16384=1 by omega,one_mul,show 16383=2^14-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    norm_num;omega

theorem gridLow (u : Small a 16384) (v : Small b 16384) :
    low (grid a) (grid b)=grid (fun i j=>min (a i j) (b i j)) := by
  let z : Mat := fun i j=>a i j+16384-b i j
  let out : Mat := fun i j=> z i j/16384*16383
  have s : Small z B := by
    intro i j m l;unfold z B;have := u i j m l;omega
  have o : Small out B := by
    intro i j m l;have h := s i j m l; unfold B at h; unfold out B;omega
  have zh : grid a+ones*16384-grid b=grid z := by
    rw [←gridConst,←gridAdd,gridSub]
    intro i j m l;have := v i j m l;omega
  have t : (grid z &&& ones*16384)/16384*16383=grid out := by
    rw [←gridConst,gridAnd s (by intro i j _ _;exact (show 16384<B by decide))]
    rw [gridEq (b:=fun i j=>z i j/16384*16384) (fun i j m l=>highBit _ (s i j m l)),
      gridMul,Nat.mul_div_cancel _ (by decide)]
    exact (gridMul (fun i j=>z i j/16384) _).symm
  dsimp only [low];rw [zh,t,gridAnd s o,gridSub]
  · exact gridEq fun i j m l=> (clamp _ _ (u i j m l) (v i j m l)).2
  · exact fun i j m l=> (clamp _ _ (u i j m l) (v i j m l)).1
end Packed

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Grid
import Shortcuts
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

variable {a : Mat} {i j n : Nat}

theorem getRow (h : Small a B) (u : i<40) :
    line (grid a) i = grid (fun _ => a i) := by
  have p : ∀ k, k<40 → row (a k)<C := fun k t=>rowLt (fun j l=>h k j t l)
  unfold line grid
  rw [pow_mul,←cp,getDigit p u,Nat.mul_comm]
  unfold lanes;rw [←pack_mul];simp

theorem mask (d j : Nat) :
    (d &&& (32767 * unitAt j))=d/B^j%B*unitAt j := by
  have h : B^j=2^(15*j) := by rw [bp,pow_mul]
  have p : 0<2^(15*j) := by positivity
  unfold unitAt
  rw [←Nat.mod_add_div (d &&& (32767 * 2^(15*j))) (2^(15*j)),Nat.and_div_two_pow,
    Nat.and_mod_two_pow,Nat.mul_mod_left,Nat.and_zero,zero_add,Nat.mul_div_cancel _ p,
    show 32767=2^15-1 by decide,Nat.and_two_pow_sub_one_eq_mod,h,bp,Nat.mul_comm]

theorem getCol (h : Small a B) (u : j<40) :
    col (grid a) j = grid (fun i _=>a i j) := by
  have p : ∀ k, k<40 → row (a k)<2^600 :=
    fun k t=>by rw [←cp];exact rowLt (a:=a) (i:=k) (fun l s=>h k l t s)
  have q : 32767 * unitAt j<2^600 := by
    have r : 15+15*j≤600 := by omega
    calc
      _ < 2^15*2^(15*j) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ 2^600 := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) r
  have eq : (grid a &&& (lanes * (32767 * unitAt j))) =
      pack C 40 (fun i=>a i j) * unitAt j := by
    unfold grid lanes
    rw [←pack_mul,←pack_mul,cp,pack_and p (by intro k _;simp only [one_mul];exact q)]
    apply pack_congr
    intro k hk
    dsimp only;rw [one_mul,mask,row,getDigit (fun l s=>h k l hk s) u]
  unfold col
  rw [eq,Nat.mul_div_cancel _ (show 0<unitAt j by unfold unitAt;positivity),←pack_mul]
  apply pack_congr;intro k _
  dsimp only;unfold units row
  rw [Nat.mul_comm,←pack_mul];simp

def update (f : Mat) (e : Edge) : Mat :=
  fun i j=>min (f i j) (min (f i e.1+1+f e.2 j) (f i e.2+1+f e.1 j))

def ok (n : Nat) (e : Edge) := e.1+1<e.2 ∧ e.2<n
def bounded (n : Nat) (a : Mat) := ∀ i j, a i j ≤ initD n i j

theorem baseBd (n : Nat) : bounded n (initD n) := fun _ _=>le_rfl
theorem updated {e : Edge} (h : bounded n a) : bounded n (update a e) :=
  fun i j=>le_trans (min_le_left _ _) (h i j)

theorem cellBound (hn : n≤40) (h : bounded n a) (i j : Nat) : a i j<40 := by
  have t := h i j;unfold initD at t;split at t <;> omega

theorem exactUpdate (hn : n≤40) (h : bounded n a) {e : Edge} (v : ok n e) :
    relax (grid a) e=grid (update a e) := by
  have m := cellBound hn h
  have small : Small a B := fun i j _ _ => (m i j).trans (by decide)
  have f : e.1<40 := by unfold ok at v;omega
  have g : e.2<40 := by unfold ok at v;omega
  unfold relax
  rw [getCol small f,getCol small g,getRow small g,getRow small f,←mul_one ones,←gridConst,
    ←gridAdd,←gridAdd,←gridAdd,←gridAdd]
  have b (x y : Nat) : Small (fun i j=>a i x+1+a y j) 16384 := by
    intro i j _ _;dsimp only;have := m i x;have := m y j;omega
  rw [gridLow (b _ _) (b _ _)]
  exact gridLow (fun i j _ _=>(m i j).trans (by decide))
    (fun i j hi hj=>lt_of_le_of_lt (min_le_left _ _) (b e.1 e.2 i j hi hj))

def total (a : Mat) := ∑ i∈range 40, ∑ j∈range 40, a i j
theorem gridRem (a : Mat) : grid a % 32767=total a % 32767 := by
  have h (f : Nat → Nat) : row f%32767=(∑ j∈range 40,f j)%32767 :=
    pack_mod B 40 f 32767 (by decide)
  have congruence (k : Nat) : (∑ i∈range k,row (a i))%32767=
      (∑ i∈range k,∑ j∈range 40,a i j)%32767 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,sum_range_succ,Nat.add_mod,ih,h,←Nat.add_mod]
  rw [grid,pack_mod C 40 _ 32767 (by decide)];exact congruence 40

theorem rem_exact (hn : n≤40) (h : bounded n a) : grid a % 32767=total a := by
  rw [gridRem]
  have x : total a≤total (initD 40) := by
    apply sum_le_sum;intro i _
    apply sum_le_sum;intro j _
    apply le_trans (h i j)
    unfold initD;split <;> split <;> omega
  have m : total (initD 40)=21320 := by decide +kernel
  exact Nat.mod_eq_of_lt (by omega)
end Packed

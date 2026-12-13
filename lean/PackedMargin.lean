import MarginalBound
import PackedDistance
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Shortcuts.Cert

-- Compute the sum of max(a-b-1,0) and the number of positive terms.
def positiveStats (O U V : Nat) : Nat × Nat :=
  let offset:=(guardBit-2)*O+U-V
  let hits:=(offset &&& (guardBit*O))/guardBit
  (((offset &&& (hits*(guardBit-1)))+hits)%(base-1),hits%(base-1))

theorem positiveStats_ok (n : Nat) (u v : Nat → Nat) (hn : n≤60)
    (hu : ∀ x,x<n → u x≤n) (hv : ∀ x,x<n → v x≤n) :
    positiveStats (units width n) (pack width u n) (pack width v n)=
    (prefixSum n (fun x=>u x-v x-1),prefixSum n (fun x=>positive (u x-v x-1))) := by
  let O:=units width n
  let off x:=(guardBit-2)+u x-v x
  let F x:=positive (u x-v x-1)
  have cst (c : Nat) : c*O=pack width (fun _=>c) n := by
    unfold O units;rw [←pack_scale];simp
  have offset : (guardBit-2)*O+pack width u n-pack width v n=pack width off n := by
    rw [cst,←pack_add,←pack_sub]
    intro x hx;have z:=hv x hx;change v x≤524286+u x;omega
  have small (x : Nat) (hx:x<n) : off x<2^width := by
    have a:=hu x hx;dsimp [off,guardBit,width];omega
  have ff (x : Nat) : F x≤1 := by dsimp [F,positive];split <;> decide
  have hits : ((pack width off n &&& (guardBit*O))/guardBit)=pack width F n := by
    have eq : pack width off n &&& (guardBit*O)=guardBit*pack width F n := by
      rw [cst,pack_and,←pack_scale]
      · apply pack_congr;intro x hx;rw [guard_mask _ (small x hx)]
        congr 1;dsimp [F,positive,off,guardBit];split <;> split <;> omega
      · exact small
      · intros;decide
    rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<guardBit)]
  have val : (pack width off n &&& (pack width F n*(guardBit-1)))+pack width F n=
      pack width (fun x=>u x-v x-1) n := by
    rw [Nat.mul_comm _ (guardBit-1),←pack_scale,pack_and,←pack_add]
    · apply pack_congr;intro x hx;have a:=hu x hx;have b:=hv x hx
      dsimp only [F,positive];split
      · simp only [Nat.mul_one,Nat.add_comm _ 1]
        change 1+((off x &&& (2^19-1)))=_
        rw [Nat.and_two_pow_sub_one_eq_mod];dsimp [off,guardBit];omega
      · simp only [Nat.mul_zero,Nat.and_zero,Nat.zero_add];omega
    · exact small
    · intro x hx;have f:=ff x;change 524287*F x<1048576;omega
  have sumCap (g : Nat → Nat) (k : Nat) (hk : k≤60) (h : ∀ i,i<n → g i≤k) :
      prefixSum n g<base-1 := by
    have bnd (j : Nat) (hi : j≤n) : prefixSum j g≤j*k := by
      induction j with
      | zero => simp [prefixSum]
      | succ j ih =>
        have a:=ih (by omega);have b:=h j (by omega)
        simp only [prefixSum,Nat.succ_mul];omega
    have b:=bnd n (Nat.le_refl _);have m:=Nat.mul_le_mul hn hk
    change _<1048575;omega
  unfold positiveStats
  change (((_ &&& (_*(guardBit-1)))+_)%(base-1),_%(base-1))=_
  rw [offset,hits,val,pack_mod _ _ _ _ (by decide),pack_mod _ _ _ _ (by decide)]
  rw [Nat.mod_eq_of_lt (sumCap (fun x=>u x-v x-1) n hn (fun x hx=>by have:=hu x hx;change u x-v x-1≤n;omega)),
      Nat.mod_eq_of_lt (sumCap F 1 (by decide) (fun x _=>ff x))]

def column (n : Nat) (e : Raw) (i : Nat) :=
  pack width (fun x=>oneMetric e x i) n
def fastCap (O ca cb : Nat) :=
  let a:=positiveStats O cb ca;let b:=positiveStats O ca cb
  min (a.1*b.2) (a.2*b.1)
theorem fastCap_ok {n : Nat} (e f : Raw) (hn:n≤60) (ha:f.1<n) (hb:f.2<n) :
    fastCap (units width n) (column n e f.1) (column n e f.2)=marginalCap n e f := by
  have bound (i x : Nat) (hi:i<n) (hx:x<n) : oneMetric e x i≤n := by
    have cap : oneMetric e x i≤path x i := Nat.min_le_left _ _;unfold path at cap;omega
  unfold fastCap column
  rw [positiveStats_ok n _ _ hn (fun x hx=>bound _ x hb hx) (fun x hx=>bound _ x ha hx),
      positiveStats_ok n _ _ hn (fun x hx=>bound _ x ha hx) (fun x hx=>bound _ x hb hx)]
  rfl
end Shortcuts.Cert

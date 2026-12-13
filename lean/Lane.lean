import Packed
set_option autoImplicit false
namespace Shortcuts.Cert

-- Each entry uses 20 bits. The top bit is reserved for comparison.
def width : Nat := 20
def base : Nat := 1048576
def guardBit : Nat := 524288
def grid (n : Nat) (f : Nat → Nat → Nat) :=
  pack (width*n) (fun x=>pack width (f x) n) n
theorem grid_ext {n : Nat} {f g : Nat → Nat → Nat} (h : ∀ x y,x<n → y<n → f x y=g x y) :
    grid n f=grid n g := pack_congr (fun x hx=>pack_congr (fun y hy=>h x y hx hy))
theorem grid_add (n : Nat) (f g : Nat → Nat → Nat) :
    grid n (fun x y=>f x y+g x y)=grid n f+grid n g := by
  unfold grid;simp only [pack_add]
theorem grid_scale (n c : Nat) (f : Nat → Nat → Nat) :
    grid n (fun x y=>c*f x y)=c*grid n f := by unfold grid;simp only [pack_scale]
theorem grid_sub (n : Nat) (f g : Nat → Nat → Nat) (h : ∀ x y,x<n → y<n → g x y≤f x y) :
    grid n (fun x y=>f x y-g x y)=grid n f-grid n g := by
  unfold grid
  rw [←pack_sub];rotate_left
  · intro x hx
    have z:=pack_add width n (fun y=>f x y-g x y) (g x)
    have eq:=pack_congr (w:=width) (n:=n) (f:=fun y=>f x y-g x y+g x y) (g:=f x)
      (fun y hy=>Nat.sub_add_cancel (h x y hx hy))
    omega
  · apply pack_congr;intro x hx
    exact pack_sub width n _ _ (fun y hy=>h x y hx hy)
theorem grid_and (n : Nat) (f g : Nat → Nat → Nat)
    (hf : ∀ x y,x<n → y<n → f x y<base) (hg : ∀ x y,x<n → y<n → g x y<base) :
    grid n f &&& grid n g=grid n (fun x y=>f x y &&& g x y) := by
  unfold grid
  rw [pack_and]
  · apply pack_congr;intro x hx
    exact pack_and width n _ _ (fun y hy=>hf x y hx hy) (fun y hy=>hg x y hx hy)
  · intro x hx;exact pack_lt width n _ (fun y hy=>hf x y hx hy)
  · intro x hx;exact pack_lt width n _ (fun y hy=>hg x y hx hy)

theorem guard_mask (a : Nat) (h : a<base) :
    a &&& guardBit=guardBit*(if guardBit≤a then 1 else 0) := by
  change a &&& (2^19)=524288*(if 524288≤a then 1 else 0)
  change a<1048576 at h
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases same : 19=j
  · subst j
    simp only [decide_true,Bool.and_true]
    rw [Nat.testBit_to_div_mod]
    by_cases large : 524288≤a
    · rw [if_pos large];change decide (a/524288%2=1)=true
      simp only [decide_eq_true_eq];omega
    · rw [if_neg large];change decide (a/524288%2=1)=false
      simp only [decide_eq_false_iff_not];omega
  · simp only [decide_eq_false same,Bool.and_false]
    split
    · change false=(2^19 : Nat).testBit j;rw [Nat.testBit_two_pow];simp [same]
    · simp

def pixelMin (ones X Y : Nat) :=
  let high:=guardBit*ones
  let chosen:=(((X+high-Y) &&& high)/guardBit)*(base-1)
  (Y &&& chosen)+(X &&& ((base-1)*ones-chosen))

theorem pixelMin_ok (n : Nat) (f g : Nat → Nat → Nat) (O : Nat)
    (ones : O=grid n (fun _ _=>1))
    (hf : ∀ x y,x<n → y<n → f x y<guardBit) (hg : ∀ x y,x<n → y<n → g x y<guardBit) :
    pixelMin O (grid n f) (grid n g)=grid n (fun x y=>min (f x y) (g x y)) := by
  let diff (x y : Nat) := f x y+guardBit-g x y
  let flag (x y : Nat) : Nat := if guardBit≤diff x y then 1 else 0
  let mask (x y : Nat) := (base-1)*flag x y
  have constG (c : Nat) : c*O=grid n (fun _ _=>c) := by
    rw [ones,←grid_scale];simp
  have guarded : grid n f + guardBit*O-grid n g=grid n diff := by
    rw [constG,←grid_add,←grid_sub]
    intro x y hx hy;have:=hg x y hx hy;omega
  have hd (x y : Nat) (hx : x<n) (hy : y<n) : diff x y<base := by
    have := hf x y hx hy;dsimp [diff,base,guardBit] at *;omega
  have flags : (grid n diff &&& (guardBit*O))=guardBit*grid n flag := by
    rw [constG,grid_and,←grid_scale]
    · apply grid_ext;intro x y hx hy;exact guard_mask _ (hd x y hx hy)
    · exact hd
    · intros;decide
  have selected : (((grid n f+guardBit*O-grid n g) &&& (guardBit*O))/guardBit)*(base-1)=grid n mask := by
    rw [guarded,flags,Nat.mul_div_cancel_left _ (by decide : 0<guardBit),Nat.mul_comm,←grid_scale]
  have hm (x y : Nat) : mask x y≤base-1 := by dsimp [mask,flag];split <;> simp
  dsimp only [pixelMin]
  rw [selected,constG,←grid_sub,grid_and,grid_and,←grid_add]
  · apply grid_ext;intro x y hx hy
    have ff:=hf x y hx hy;have gg:=hg x y hx hy
    have af : f x y &&& (base-1)=f x y := Nat.and_two_pow_sub_one_of_lt_two_pow (n:=20) (by dsimp [base,guardBit] at *;omega)
    have ag : g x y &&& (base-1)=g x y := Nat.and_two_pow_sub_one_of_lt_two_pow (n:=20) (by dsimp [base,guardBit] at *;omega)
    dsimp only [mask,flag,diff]
    split <;> rename_i h
    · simp only [Nat.mul_one,Nat.sub_self,Nat.and_zero,Nat.add_zero,ag]
      exact (Nat.min_eq_right (by omega)).symm
    · simp only [Nat.mul_zero,Nat.and_zero,Nat.sub_zero,Nat.zero_add,af]
      exact (Nat.min_eq_left (by omega)).symm
  all_goals first
    | exact fun x y _ _=>(hm x y)
    | intro x y hx hy;have h:=hf x y hx hy;have h':=hg x y hx hy;have m:=hm x y;dsimp only [base,guardBit] at *;omega

end Shortcuts.Cert

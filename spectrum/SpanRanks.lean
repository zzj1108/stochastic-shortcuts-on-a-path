import GainFormula
import Numerics
set_option autoImplicit false
namespace Shortcuts
-- Clear small coefficients before the arithmetic solver handles equalities.
private theorem mul2L (x : Nat) : 2*x=x+x := by omega
private theorem mul2R (x : Nat) : x*2=x+x := by omega
private theorem mul3L (x : Nat) : 3*x=x+x+x := by omega
private theorem mul3R (x : Nat) : x*3=x+x+x := by omega
private theorem mul4L (x : Nat) : 4*x=x+x+x+x := by omega
private theorem mul4R (x : Nat) : x*4=x+x+x+x := by omega
private theorem mul6L (x : Nat) : 6*x=x+x+x+x+x+x := by omega
private theorem mul6R (x : Nat) : x*6=x+x+x+x+x+x := by omega
private theorem mul8L (x : Nat) : 8*x=x+x+x+x+x+x+x+x := by omega
private theorem mul8R (x : Nat) : x*8=x+x+x+x+x+x+x+x := by omega
private theorem mul12L (x : Nat) : 12*x=x+x+x+x+x+x+x+x+x+x+x+x := by omega
private theorem mul12R (x : Nat) : x*12=x+x+x+x+x+x+x+x+x+x+x+x := by omega
private theorem mul24L (x : Nat) : 24*x=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
private theorem mul24R (x : Nat) : x*24=x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x+x := by omega
macro "natPoly" : tactic => `(tactic|(
  simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,
    Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add,mul2L,mul2R,mul3L,mul3R,mul4L,mul4R,mul6L,mul6R,mul8L,mul8R,mul12L,mul12R,mul24L,mul24R] at *
  <;> (try simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at *)
  <;> omega))
theorem wings_even (m : Nat) : wing (2*m)=m*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,wing,ih]
    natPoly
theorem wings_odd (m : Nat) : wing (2*m+1)=m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+2 by omega,wing,ih]
    natPoly
theorem inner_even (m : Nat) : 6*interior (2*m)=m*(m+1)*(2*m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,interior]
    rw [show 2*m+2=2*(m+1) by omega,wings_even,Nat.mul_add,ih]
    natPoly
theorem inner_odd (m : Nat) : 3*interior (2*m+1)=m*(m+1)*(m+2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+2 by omega,interior]
    rw [show 2*m+1+2=2*(m+1)+1 by omega,wings_odd,Nat.mul_add,ih]
    natPoly

-- Pick two chords in a path with n=2(l+m+1). Their left tails are equal.
def central {n : Nat} (l m : Nat) (hn : n=2*(l+m+1)) : Chord n :=
  (⟨l,by omega⟩,⟨l+2*m+1,by omega⟩)
def shorter {n : Nat} (l m : Nat) (hn : n=2*(l+m+1)) : Chord n :=
  (⟨l,by omega⟩,⟨l+2*m,by omega⟩)
def mirrorShort {n : Nat} (l m : Nat) (hn : n=2*(l+m+1)) : Chord n :=
  (⟨l+1,by omega⟩,⟨l+2*m+1,by omega⟩)
def chordGain {n : Nat} (e : Chord n) := singleGain e.1 e.2

theorem centralGain {n l m : Nat} (hn : n=2*(l+m+1)) :
    chordGain (central l m hn) = l*l*(2*m)+(l+l)*wing (2*m+1)+interior (2*m+1) := by
  unfold chordGain; rw [singleGain_formula]
  · simp only [central]
    rw [show l+2*m+1-l=2*m+1 by omega,show n-1-(l+2*m+1)=l by omega]
    simp
  · change l≤l+2*m+1; omega

theorem shorterGain {n l m : Nat} (hn : n=2*(l+m+1)) :
    chordGain (shorter l m hn) = l*(l+1)*(2*m-1)+(l+(l+1))*wing (2*m)+interior (2*m) := by
  unfold chordGain; rw [singleGain_formula]
  · simp only [shorter]
    rw [show l+2*m-l=2*m by omega,show n-1-(l+2*m)=l+1 by omega]
  · change l≤l+2*m; omega

theorem mirroredGain {n l m : Nat} (hn : n=2*(l+m+1)) :
    chordGain (mirrorShort l m hn) = chordGain (shorter l m hn) := by
  rw [shorterGain]; unfold chordGain; rw [singleGain_formula]
  · simp only [mirrorShort]
    rw [show l+2*m+1-(l+1)=2*m by omega,show n-1-(l+2*m+1)=l by omega]
    ac_rfl
  · change l+1≤l+2*m+1; omega

#print axioms inner_even
#print axioms inner_odd

theorem central_difference {n l m : Nat} (hn : n=2*(l+m+1)) (hm : 0<m) :
    2*chordGain (central l m hn) + m*(m-1) =
      2*chordGain (shorter l m hn) + 2*(l*(l+1)) := by
  rw [centralGain,shorterGain,wings_even,wings_odd]
  have he := inner_even m
  have ho := inner_odd m
  cases m with
  | zero => omega
  | succ j =>
    rw [show 2*(j+1)-1=2*j+1 by omega,show j+1-1=j by omega]
    natPoly

-- The algebraic Pell invariant now measures the actual shortest-path gain.
theorem pell_graph_gap (l m : Nat) (hm : 0<m) :
    let n := 2*(l+m+1)
    let q := central (n:=n) l m rfl
    let u := shorter (n:=n) l m rfl
    2*((chordGain q : Int)-(chordGain u : Int))=Pell.twiceGap l m := by
  dsimp only
  have eq := central_difference (n:=2*(l+m+1)) (l:=l) (m:=m) rfl hm
  have intEq := congrArg (fun v : Nat => (v : Int)) eq
  simp only [Int.natCast_add,Int.natCast_mul] at intEq
  have sub : ((m-1 : Nat) : Int)=(m : Int)-1 := by omega
  rw [sub] at intEq
  change 2*(chordGain (central l m rfl) : Int)+(m : Int)*((m : Int)-1) =
    2*(chordGain (shorter l m rfl) : Int)+2*((l : Int)*((l : Int)+1)) at intEq
  unfold Pell.twiceGap
  omega

theorem orbit_graph_gap (seed : Int × Int) (hs : seed=(7,5) ∨ seed=(21,15)) (j : Nat) :
    let s := Pell.orbit seed j
    let l := (Pell.leftTail s).toNat
    let m := (Pell.halfSpan s).toNat
    let n := 2*(l+m+1)
    let q := central (n:=n) l m rfl
    let u := shorter (n:=n) l m rfl
    (n : Int)=Pell.size s ∧ chordGain q = chordGain u + (if seed=(7,5) then 0 else 1) := by
  let s := Pell.orbit seed j
  have hz : 0<seed.1 ∧ 0<seed.2 := by rcases hs with rfl|rfl <;> decide
  have parity : seed.1%2=1 ∧ seed.2%2=1 := by rcases hs with rfl|rfl <;> decide
  obtain ⟨z,w⟩ := Pell.positive_orbit seed hz.1 hz.2 j
  obtain ⟨oz,ow⟩ := Pell.odd_orbit seed parity.1 parity.2 j
  change 0<s.1 at z; change 0<s.2 at w
  change s.1%2=1 at oz; change s.2%2=1 at ow
  have hL : 0≤Pell.leftTail s := by unfold Pell.leftTail; omega
  have hM : 0<Pell.halfSpan s := by unfold Pell.halfSpan; omega
  have hm : 0<(Pell.halfSpan s).toNat := by omega
  have h := pell_graph_gap (Pell.leftTail s).toNat _ hm
  rw [Int.toNat_of_nonneg hL, Int.toNat_of_nonneg (by omega : 0≤Pell.halfSpan s)] at h
  dsimp only
  constructor
  · change ((2*((Pell.leftTail s).toNat+(Pell.halfSpan s).toNat+1) : Nat) : Int)=Pell.size s
    simp only [Int.natCast_mul,Int.natCast_add,Int.toNat_of_nonneg hL,Int.toNat_of_nonneg (by omega : 0≤Pell.halfSpan s)]
    unfold Pell.leftTail Pell.halfSpan Pell.size
    omega
  · change chordGain _ = chordGain _ + _
    have gap : Pell.twiceGap (Pell.leftTail s) (Pell.halfSpan s) =
        (if seed=(7,5) then 0 else 2) := by
      dsimp [s]; rcases hs with rfl|rfl
      · simpa using (Pell.gap_sequences j).1
      · simpa using (Pell.gap_sequences j).2
    rw [gap] at h
    dsimp [s] at h
    split
    · rename_i hseed; rw [if_pos hseed] at h; omega
    · rename_i hseed; rw [if_neg hseed] at h; omega

#print axioms central_difference
#print axioms orbit_graph_gap
end Shortcuts

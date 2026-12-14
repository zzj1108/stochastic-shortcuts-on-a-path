import SlowThreshold
import OptimumPosition
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Shortcuts

def radius := 21000000*(upperConstant*16003+3)
theorem local_competitor {n : Nat} {a : Profile} (q e f : Chord n) (hq : bestSingle q)
    (ha : Initial n a) (leg : valid e f=true) (hn : sizeCut≤n)
    (cross : n*(a.solo-(profile e f).solo)≤upperConstant*((profile e f).joint-a.joint)) :
    moveCost e q ≤ radius ∧ moveCost f q ≤ radius := by
  have small := Nat.le_trans (by decide : 2048≤sizeCut) hn
  have s : 2*chordGain q≤a.solo+2*n := by
    have room := leftRoom q hq 1 small
    have v := shift_legal q hq.1 1 (by decide) room
    have t := ha.top _ ⟨q,leftShift q 1,v,rfl⟩
    have h := shift_loss q hq 1 room
    rw [singles] at t
    omega
  let D := moveCost e q
  let E := moveCost f q
  let T := max D E
  let K := upperConstant*16003+3
  let L := a.solo-(profile e f).solo
  have pos : 0<n := by omega
  obtain ⟨he,hf,_⟩ := (valid_iff ..).mp leg
  have ub : (profile e f).joint≤chordGain q+n*(n*(2*D+E)) := by
    have h := (totalStability e f q).1
    change total (relax pathDist q.1 q.2)≤total (bothDist e f)+n*(n*(2*D+E)) at h
    change _-total (bothDist e f)≤(_-total (relax pathDist q.1 q.2))+_
    omega
  have low := (initial_proximity q hq ha small).2
  have ht : n*(2*D+E)≤n*(3*T) :=
    Nat.mul_le_mul_left _ (by dsimp [T];omega)
  have b : (profile e f).joint-a.joint≤n*(n*(3*T+16000)) := by
    have x := Nat.mul_le_mul_left n ht
    rw [Nat.mul_add n (3*T) 16000,Nat.mul_add n (n*(3*T)) (n*16000),
      show n*(n*16000)=16000*(n*n) by ac_rfl];omega
  have l : L ≤ upperConstant*(n*(3*T+16000)) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [show n*(upperConstant*(n*(3*T+16000)))=upperConstant*(n*(n*(3*T+16000))) by ac_rfl]
    exact Nat.le_trans cross (Nat.mul_le_mul_left _ b)
  have qe := quadratic_location q e hq he (by omega)
  have qf := quadratic_location q f hq hf (by omega)
  change n*(D*D)≤_ at qe;change n*(E*E)≤_ at qf
  have cost : n*(T*T) ≤ 21000000*(L+3*n) := by
    have ge := hq.2 e he;have gf := hq.2 f hf
    have hj : a.solo≤L+chordGain e+chordGain f := by
      dsimp only [L];rw [singles];omega
    unfold T;rw [Nat.max_def];split <;> omega
  have cap : T≤radius := by
    by_cases pt : 0<T
    · have y := Nat.mul_le_mul_left (upperConstant*n) (by omega : 3*T+16000≤16003*T)
      rw [show upperConstant*n*(3*T+16000)=upperConstant*(n*(3*T+16000)) by ac_rfl,
        show upperConstant*n*(16003*T)=upperConstant*16003*(n*T) by ac_rfl] at y
      have nn : n≤n*T := Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left _ pt)
      have mx : L+3*n ≤ K*(n*T) := by unfold K;rw [Nat.add_mul];omega
      have t := Nat.le_trans cost (Nat.mul_le_mul_left _ mx)
      rw [show 21000000*(K*(n*T))=(n*T)*radius by change _=n*T*(21000000*K); ac_rfl,
        ←Nat.mul_assoc] at t
      exact Nat.le_of_mul_le_mul_left t (Nat.mul_pos pos pt)
    · omega
  dsimp [T,D,E] at cap
  omega

#print axioms local_competitor
end Shortcuts

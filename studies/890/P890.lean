import Std
set_option exponentiation.threshold 2048
set_option maxHeartbeats 24000000
set_option maxRecDepth 50000
namespace S890

namespace Test
structure Board where
  sites : Nat
  need : Nat
  tokens : List Nat
  labels : List Nat
  six : List Nat
  marked : List Nat


def cycles : List Nat := [16842756, 17302536, 33817104, 33882628, 67112976, 67638280, 2147877380, 2155872768, 2164392964, 2172650504, 2214724608, 2214986256, 2222986248, 4295497736, 4303360008, 4312336392, 4320198664, 4328527888, 4328589312, 4336914960, 4336976384, 8590327812, 8590460928, 8607368196, 8623753232, 8623818756, 8657436688, 8657699840]
def forbidden : List Nat := [2164655116, 4345895948, 6501631500, 12986489880]
def boards : List Board := [
  ⟨12, 2, [], [], [], [0, 1, 2, 3, 12, 13, 14, 15, 24, 25, 26, 27]⟩,
  ⟨12, 2, [], [], [], [0, 1, 2, 4, 12, 13, 14, 16, 24, 25, 26, 28]⟩,
  ⟨12, 2, [], [], [], [0, 1, 2, 4, 12, 13, 14, 16, 24, 25, 26, 28]⟩,
  ⟨12, 2, [], [], [], [0, 1, 2, 5, 12, 13, 14, 17, 24, 25, 26, 29]⟩,
  ⟨12, 2, [], [], [], [0, 1, 3, 4, 12, 13, 15, 16, 24, 25, 27, 28]⟩,
  ⟨12, 2, [], [], [], [0, 1, 3, 4, 12, 13, 15, 16, 24, 25, 27, 28]⟩,
  ⟨12, 2, [], [], [], [0, 1, 3, 4, 12, 13, 15, 16, 24, 25, 27, 28]⟩,
  ⟨12, 2, [], [], [], [0, 1, 3, 5, 12, 13, 15, 17, 24, 25, 27, 29]⟩,
  ⟨12, 2, [], [], [], [0, 1, 3, 5, 12, 13, 15, 17, 24, 25, 27, 29]⟩,
  ⟨12, 2, [], [], [], [0, 1, 4, 5, 12, 13, 16, 17, 24, 25, 28, 29]⟩,
  ⟨12, 2, [], [], [], [0, 2, 3, 4, 12, 14, 15, 16, 24, 26, 27, 28]⟩,
  ⟨12, 2, [], [], [], [0, 2, 3, 4, 12, 14, 15, 16, 24, 26, 27, 28]⟩,
  ⟨12, 2, [], [], [], [0, 2, 3, 4, 12, 14, 15, 16, 24, 26, 27, 28]⟩,
  ⟨12, 2, [], [], [], [0, 2, 3, 4, 12, 14, 15, 16, 24, 26, 27, 28]⟩,
  ⟨12, 2, [], [], [], [0, 2, 3, 5, 12, 14, 15, 17, 24, 26, 27, 29]⟩,
  ⟨12, 2, [], [], [], [0, 2, 3, 5, 12, 14, 15, 17, 24, 26, 27, 29]⟩,
  ⟨12, 2, [], [], [], [0, 2, 3, 5, 12, 14, 15, 17, 24, 26, 27, 29]⟩,
  ⟨12, 2, [], [], [], [0, 2, 3, 5, 12, 14, 15, 17, 24, 26, 27, 29]⟩,
  ⟨12, 2, [], [], [], [0, 2, 3, 5, 12, 14, 15, 17, 24, 26, 27, 29]⟩,
  ⟨12, 2, [], [], [], [0, 2, 4, 5, 12, 14, 16, 17, 24, 26, 28, 29]⟩,
  ⟨12, 2, [], [], [], [0, 2, 4, 5, 12, 14, 16, 17, 24, 26, 28, 29]⟩,
  ⟨12, 2, [], [], [], [0, 2, 4, 5, 12, 14, 16, 17, 24, 26, 28, 29]⟩,
  ⟨12, 2, [], [], [], [0, 3, 4, 5, 12, 15, 16, 17, 24, 27, 28, 29]⟩,
  ⟨12, 2, [], [], [], [0, 3, 4, 5, 12, 15, 16, 17, 24, 27, 28, 29]⟩,
  ⟨12, 2, [], [], [], [0, 3, 4, 5, 12, 15, 16, 17, 24, 27, 28, 29]⟩,
  ⟨12, 2, [], [], [], [0, 3, 4, 5, 12, 15, 16, 17, 24, 27, 28, 29]⟩,
  ⟨12, 2, [], [], [], [5, 31, 35]⟩,
  ⟨12, 2, [], [], [], [5, 31, 35]⟩,
  ⟨12, 2, [], [2, 16], [], [31, 35]⟩,
  ⟨12, 2, [], [2, 16, 19, 22], [], []⟩,
  ⟨12, 2, [], [2, 16, 19, 22], [], []⟩,
  ⟨12, 2, [], [2, 16, 19, 22], [], [31]⟩,
  ⟨12, 2, [], [2, 16, 19, 22], [], [31]⟩,
  ⟨12, 2, [], [2, 16, 19, 22], [], [31, 35]⟩,
  ⟨12, 2, [], [2, 16, 19, 22], [], [35]⟩,
  ⟨12, 2, [], [2, 16, 19, 22], [], [35]⟩,
  ⟨12, 2, [], [6, 19], [], []⟩,
  ⟨12, 2, [], [6, 19], [], []⟩,
  ⟨12, 2, [], [6, 19], [], []⟩,
  ⟨12, 2, [], [6, 19], [], []⟩,
  ⟨12, 2, [], [6, 19], [], []⟩,
  ⟨12, 2, [], [6, 19], [], []⟩,
  ⟨12, 2, [], [15, 19, 20], [], []⟩,
  ⟨12, 2, [], [15, 19, 20], [], []⟩,
  ⟨12, 2, [], [15, 19, 20], [], []⟩,
  ⟨12, 2, [], [15, 19, 20], [], []⟩,
  ⟨12, 2, [], [17, 19, 20, 22], [], [5]⟩,
  ⟨12, 2, [], [17, 19, 20, 22], [], [5]⟩,
  ⟨12, 2, [], [17, 19, 20, 22], [], [5, 31]⟩,
  ⟨12, 2, [], [17, 19, 20, 22], [], [5, 31]⟩,
  ⟨12, 2, [], [17, 19, 20, 22], [], [5, 35]⟩,
  ⟨12, 2, [], [17, 19, 20, 22], [], [5, 35]⟩,
  ⟨12, 2, [], [17, 20], [], [5, 31, 35]⟩,
  ⟨12, 2, [], [17, 20], [], [5, 31, 35]⟩,
  ⟨12, 2, [], [19], [], []⟩,
  ⟨12, 2, [], [19], [], []⟩,
  ⟨12, 2, [], [19], [], []⟩,
  ⟨12, 2, [], [19], [], []⟩,
  ⟨12, 2, [], [19], [], []⟩,
  ⟨12, 2, [], [19], [], []⟩,
  ⟨12, 2, [], [19], [], []⟩,
  ⟨12, 2, [], [19], [], []⟩,
  ⟨12, 2, [], [19, 20], [], []⟩,
  ⟨12, 2, [], [19, 20], [], []⟩,
  ⟨12, 2, [], [19, 22], [], [5]⟩,
  ⟨12, 2, [], [19, 22], [], [5]⟩,
  ⟨12, 2, [], [19, 22], [], [5, 31]⟩,
  ⟨12, 2, [], [19, 22], [], [5, 31]⟩,
  ⟨12, 2, [], [19, 22], [], [5, 35]⟩,
  ⟨12, 2, [], [19, 22], [], [5, 35]⟩,
  ⟨12, 2, [40970, 2621450, 2622080, 167772170, 167772800, 167813120, 10737418880, 10737459200, 10740039680], [], [167813130, 10740040320], [0, 2, 4, 5, 12, 14, 16, 17, 24, 26, 28, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160], [17, 17, 22, 22], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160], [17, 17, 22, 22], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160], [17, 17, 22, 22], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160], [17, 17, 22, 22], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160], [17, 17, 22, 22], [], [15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160], [17, 17, 22, 22], [], [15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160], [17, 17, 22, 22], [], [17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160, 335544340, 21480079360], [], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160, 335544340, 21480079360], [17, 17], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160, 335544340, 21480079360], [17, 17], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160, 335544340, 21480079360], [17, 17], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160, 335544340, 21480079360], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160, 335544340, 21480079360], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160, 335544340, 21480079360], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160, 335544340, 21480079360], [17, 17, 22, 22], [], [15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160, 335544340, 21480079360], [17, 17, 22, 22], [], [15, 17, 19, 29]⟩,
  ⟨12, 2, [81940, 5242900, 5244160, 335544340, 21480079360], [17, 17, 22, 22], [], [17, 19, 29]⟩,
  ⟨12, 2, [83906560], [], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [83906560], [17, 17], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [83906560], [17, 17], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [83906560], [17, 17], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [83906560], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [83906560], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [83906560], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [83906560], [17, 17, 22, 22], [], [15, 17, 19, 29]⟩,
  ⟨12, 2, [83906560], [17, 17, 22, 22], [], [15, 17, 19, 29]⟩,
  ⟨12, 2, [83906560], [17, 17, 22, 22], [], [17, 19, 29]⟩,
  ⟨12, 2, [604127232], [], [], [31, 35]⟩,
  ⟨12, 2, [604127232], [3, 17, 19, 20, 22], [], []⟩,
  ⟨12, 2, [604127232], [3, 17, 19, 20, 22], [], []⟩,
  ⟨12, 2, [604127232], [3, 17, 19, 20, 22], [], []⟩,
  ⟨12, 2, [604127232], [3, 17, 19, 20, 22], [], [31]⟩,
  ⟨12, 2, [604127232], [3, 17, 19, 20, 22], [], [31]⟩,
  ⟨12, 2, [604127232], [3, 17, 19, 20, 22], [], [31]⟩,
  ⟨12, 2, [604127232], [3, 17, 19, 20, 22], [], [35]⟩,
  ⟨12, 2, [604127232], [3, 17, 19, 20, 22], [], [35]⟩,
  ⟨12, 2, [604127232], [3, 17, 19, 20, 22], [], [35]⟩,
  ⟨12, 2, [604127232], [3, 17, 20], [], [31, 35]⟩,
  ⟨12, 2, [604127232], [3, 17, 20], [], [31, 35]⟩,
  ⟨12, 2, [604127232], [3, 17, 20], [], [31, 35]⟩,
  ⟨12, 2, [604127232], [19, 22], [], []⟩,
  ⟨12, 2, [604127232], [19, 22], [], [31]⟩,
  ⟨12, 2, [604127232], [19, 22], [], [35]⟩,
  ⟨12, 2, [805504032], [2, 16, 17, 20], [], [31, 35]⟩,
  ⟨12, 2, [805504032], [2, 16, 17, 20], [], [31, 35]⟩,
  ⟨12, 2, [805504032], [2, 16, 17, 20], [], [31, 35]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], []⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], []⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], []⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], []⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], []⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], []⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [31]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [31]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [31]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [31]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [31]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [31]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [31, 35]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [31, 35]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [31, 35]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [35]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [35]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [35]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [35]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [35]⟩,
  ⟨12, 2, [805504032, 8860534272, 17448371200], [2, 16, 17, 19, 20, 22], [], [35]⟩,
  ⟨12, 2, [1090523200, 9663676992, 9682555392], [4, 17, 19, 21], [], []⟩,
  ⟨12, 2, [1090523200, 9663676992, 9682555392], [4, 17, 19, 21], [], []⟩,
  ⟨12, 2, [18253612096], [], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [18253612096], [17, 17], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [18253612096], [17, 17], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [18253612096], [17, 17], [], [13, 15, 17, 19, 29]⟩,
  ⟨12, 2, [18253612096], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [18253612096], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [18253612096], [17, 17, 22, 22], [], [13, 17, 19, 29]⟩,
  ⟨12, 2, [18253612096], [17, 17, 22, 22], [], [15, 17, 19, 29]⟩,
  ⟨12, 2, [18253612096], [17, 17, 22, 22], [], [15, 17, 19, 29]⟩,
  ⟨12, 2, [18253612096], [17, 17, 22, 22], [], [17, 19, 29]⟩,
  ⟨13, 2, [], [6, 19], [], []⟩,
  ⟨13, 2, [], [6, 19], [], []⟩,
  ⟨18, 3, [], [], [], []⟩]


-- Removing any contained cycle gives a smaller uncovered arc set.
inductive Peel : Nat → Prop where
  | empty : Peel 0
  | step {m : Nat} (v : Nat) (h : v ∈ cycles) (inside : m &&& v = v)
      (sub : Peel (m ^^^ v)) : Peel m

def deny : Nat → Nat → Bool
  | 0, m => m != 0 && cycles.all fun v => (m &&& v) != v
  | n+1, m => m != 0 && cycles.all fun v => (m &&& v) != v || deny n (m ^^^ v)

theorem denySound (n m : Nat) (d : deny n m = true) (p : Peel m) : False := by
  induction n generalizing m with
  | zero =>
    simp only [deny, Bool.and_eq_true, List.all_eq_true,bne_iff_ne] at d
    cases p with
    | empty => exact d.1 rfl
    | step v h a _ => exact d.2 v h a
  | succ n ih =>
    simp only [deny, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Bool.or_eq_true] at d
    cases p with
    | empty => exact d.1 rfl
    | step v h a sub => exact ih _ ((d.2 v h).resolve_left (fun u => u a)) sub

theorem cycleCheck : forbidden.all (deny 5) = true := by decide
theorem lineImpossible (m : Nat) (h : m ∈ forbidden) : ¬Peel m :=
  denySound _ _ (List.all_eq_true.mp cycleCheck m h)

-- Conservation of a fixed exterior label along a line.
theorem oneGap (ins outs : List Nat) (i o : Nat)
    (recorded : ins=outs) (total : ins.sum+i=outs.sum+o) : i=o := by
  rw [recorded] at total
  omega

-- Colour of a residual arc = the exterior row used by the matching.
def MatchPair (a b c d : Nat) : Prop :=
  (a=c ∧ b=d) ∨ (a=d ∧ b=c)

structure Four (f : Nat → Nat → Nat) : Prop where
  at0 : MatchPair (f 2 0) (f 3 0) (f 0 3) (f 0 4)
  at2 : MatchPair (f 4 2) (f 5 2) (f 2 0) (f 2 5)
  at4 : MatchPair (f 0 4) (f 1 4) (f 4 1) (f 4 2)
  at5 : MatchPair (f 1 5) (f 2 5) (f 5 2) (f 5 3)
  anti03 : f 0 3 ≠ f 3 0
  anti25 : f 2 5 ≠ f 5 2
  anti14 : f 1 4 ≠ f 4 1
  out1 : f 1 4 ≠ f 1 5

theorem threeColours {f : Nat → Nat → Nat} (h : Four f) :
    f 4 1 ≠ f 1 4 ∧ f 4 1 ≠ f 1 5 ∧ f 1 4 ≠ f 1 5 := by
  have a := h.at0.resolve_right (fun q => h.anti03 q.2.symm)
  have b := h.at2.resolve_left (fun q => h.anti25 q.2.symm)
  have c := h.at4.resolve_right (fun q => h.anti14 q.2)
  have d := h.at5.resolve_right (fun q => h.anti25 q.2)
  refine ⟨Ne.symm h.anti14, ?_, h.out1⟩
  intro eq
  exact h.anti03 (a.1.symm.trans (b.2.symm.trans (d.1.symm.trans
    (eq.symm.trans (c.1.symm.trans a.2.symm)))))

def TwoSlots (f : Nat → Nat → Nat) : Prop := ∃ u v : Nat,
  (f 4 1=u ∨ f 4 1=v) ∧ (f 1 4=u ∨ f 1 4=v) ∧ (f 1 5=u ∨ f 1 5=v)

theorem fourFail {f : Nat → Nat → Nat} (h : Four f) (cap : TwoSlots f) : False := by
  obtain ⟨u,v,w⟩ := cap
  have := threeColours h
  omega

def disjoint (l : List Nat) : Bool :=
  l.any fun x => l.any fun y => (x &&& y) == 0

def Two (l : List Nat) : Prop := ∃ x ∈ l, ∃ y ∈ l, x &&& y = 0

theorem twoSound {l : List Nat} (h : Two l) : disjoint l=true := by
  obtain ⟨x,a,y,b,e⟩ := h
  exact List.any_eq_true.mpr ⟨x,a,List.any_eq_true.mpr ⟨y,b,beq_iff_eq.mpr e⟩⟩

def rigid (b : Board) : Bool := b.sites==12 && b.need==2 &&
  b.labels.all fun i => i>=16 && i%8 != 3 && i%8 != 4

def row (b : Board) := [0,2,4,5].all (fun i => b.marked.contains i)
def audit (b : Board) : Bool :=
  decide (2≤b.need) && (!disjoint b.tokens || (rigid b && (!disjoint b.six || row b)))

theorem boardsOK : boards.length=156 ∧ boards.all audit=true := by decide

-- Geometric interface for a suffix of a selection of ten trees.
structure Reach (b : Board) : Prop where
  leaves : 2≤b.need → Two b.tokens
  large : rigid b=true → Two b.six
  colours : rigid b=true → row b=true → ∃ f, Four f ∧ TwoSlots f

theorem closeBoard (b : Board) (h : b ∈ boards) (p : Reach b) : False := by
  have q := List.all_eq_true.mp boardsOK.2 b h
  simp only [audit, Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at q
  have a := twoSound (p.leaves q.1)
  obtain ⟨r,t⟩ := q.2.resolve_left (by simp [a])
  have d := twoSound (p.large r)
  obtain ⟨f,hf,k⟩ := p.colours r (t.resolve_left (by simp [d]))
  exact fourFail hf k
end Test


namespace Count

-- One connected component, including a possible isolated cell.
structure Piece where
  n : Nat
  h : Nat
  a : Nat
  i : Nat
  connected : n+h≤i+1
  slots : i≤n+a
  multi : 2*h≤i

def tree (p : Piece) : Nat :=
  if p.n+p.h=p.i+1 ∧ p.i=p.n+p.a then 1 else 0

theorem component (p : Piece) :
    p.h≤p.a+tree p ∧ (tree p=1 → 2≤p.n ∧ p.h=p.a+1) := by
  have := p.connected
  have := p.slots
  have := p.multi
  unfold tree
  split <;> omega

def total (ps : List Piece) (f : Piece → Nat) := (ps.map f).sum

theorem sumBound (ps : List Piece) :
    total ps Piece.h ≤ total ps Piece.a + total ps tree := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    have := component p
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem leaves (n h f extra branch : Nat)
    (partners : 2*h+extra+1=n+h)
    (cells : f≤n) (degrees : f+2*(n-f)+branch+1=n+h) :
    f=2+extra+branch := by omega

theorem threshold (k t m left : Nat) (num : k+t+m=10)
    (sites : 2*k+3*t+left=36) (big : 4*m≤left) :
    4≤2*k+t ∧ left=4*m+(2*k+t-4) := by omega

theorem packing (m w a b : Nat) (num : a+b=m) (sites : 4*a+5*b≤4*m+w) :
    m-w≤a := by omega

theorem suffix (m w a b d : Nat) (num : a+b+d=m)
    (sites : 4*a+5*b+6*d≤4*m+w) : b+2*d≤w := by omega

theorem terminal (q r rest : Nat) (budget : (q-1)+(r-1)+rest=5)
    (left : 3≤q) (right : 3≤r) : q=3 ∨ r=3 := by omega

structure Book where
  pieces : List Piece
  partners : Nat
  area : total pieces Piece.n=36
  tally : partners + total pieces Piece.a = 864 + total pieces Piece.h

-- The finite reduction from a ten-tree selection uses the manuscript
-- and the enumeration. No construction of this map from a graph is assumed
-- to be verified by the Lean kernel.
def Profile (b : Book) : Prop :=
  10≤total b.pieces tree →
    (∃ m ∈ Test.forbidden, Test.Peel m) ∨ (∃ p ∈ Test.boards, Test.Reach p)

theorem ten (b : Book) (h : 874≤b.partners) : 10≤total b.pieces tree := by
  have := b.tally
  have := sumBound b.pieces
  omega

theorem ceiling (b : Book) (h : Profile b) : b.partners≤873 := by
  by_cases u : 874≤b.partners
  · exfalso
    rcases h (ten b u) with ⟨m,hm,p⟩ | ⟨r,hr,p⟩
    · exact Test.lineImpossible m hm p
    · exact Test.closeBoard r hr p
  · omega

theorem allTypes (n area : Nat) (sh : area=36 ∨ area≤30)
    (load : n≤25*area) (six : area=36 → ∃ b : Book, Profile b ∧ b.partners=n) :
    n≤873 := by
  rcases sh with a|a
  · obtain ⟨b,h,rfl⟩ := six a
    exact ceiling b h
  · omega

theorem many (A D H count : Nat) (demand : 8133216000≤D)
    (mix : D≤3*A)
    (price : 100*D+161*A≤4*H+2800*290472000)
    (massBound : H≤40*A+(873-40)*36*count) : 22602≤count := by omega
end Count


namespace Price
-- i = 0,...,5 corresponds to 35,45,46,55,56,66 in that order.
abbrev Idx := Fin 6
def a (i : Idx) : Nat := if i.val=0 then 3 else if i.val≤2 then 4 else if i.val≤4 then 5 else 6
def b (i : Idx) : Nat := if i.val=0 ∨ i.val=1 ∨ i.val=3 then 5 else 6
def row (j : Idx) (f : Bool) := if f then b j else a j
def col (j : Idx) (f : Bool) := if f then a j else b j
def area (i : Idx) := a i * b i
def d (i : Idx) := if i.val=0 then 3 else 2
def weight (p : Bool) (i : Idx) : Nat :=
  if p then (if i.val=0 then 6360 else if i.val=1 then 3708 else if i.val=2 then 6152 else if i.val=3 then 3031 else if i.val=4 then 4355 else 6152)
  else if i.val=0 then 168 else if i.val=1 then 100 else if i.val=2 then 157 else if i.val=3 then 81 else if i.val=4 then 115 else 157
def prize (p : Bool) (i : Idx) : Nat :=
  if p then (if i.val=0 then 12720 else if i.val=1 then 17256 else if i.val=2 then 40092 else if i.val=3 then 12126 else if i.val=4 then 29310 else 55368)
  else if i.val=0 then 336 else if i.val=1 then 472 else if i.val=2 then 1026 else if i.val=3 then 324 else if i.val=4 then 774 else 1413

def slot (p : Bool) (n : Nat) : Nat :=
  if p then (if n=6 then 1855 else if n=5 then 3180 else if n=4 then 2574 else 0)
  else if n=6 then 49 else if n=5 then 84 else if n=4 then 66 else 0
def same (p : Bool) (n : Nat) : Nat :=
  if n=6 then (if p then 2442 else 59) else 0
def budget (p : Bool) (n : Nat) := slot p n*(n-3)+same p n
def reserve (p : Bool) (i : Idx) := budget p (a i)+budget p (b i)
def inside (n h : Nat) := 2*h-n
def legal (n m h : Nat) : Bool :=
  h≤n && h≤m && 2*(inside n h+inside m h)≤h*(h-1)
def equalAxis (n m h : Nat) : Bool := n==h && m==h

-- Internal edges of the second order spend slots in the first support.
def fee (p : Bool) (n m h : Nat) :=
  2*(slot p n * inside m h + slot p m * inside n h) +
  (if equalAxis n m h then 2*same p n*h else 0)

def target (p : Bool) (i j : Idx) := prize p i+prize p j
def different (i j : Idx) (f : Bool) (h k : Nat) :=
  !(equalAxis (a i) (row j f) h || equalAxis (b i) (col j f) k)
def bill (p : Bool) (i j : Idx) (f : Bool) (h k : Nat) :=
  fee p (a i) (row j f) h*k + fee p (b i) (col j f) k*h
def income (p : Bool) (i j : Idx) (f : Bool) (h k : Nat) :=
  if different i j f h k then target p i j else 0

def test (i j : Idx) (f : Bool) (x y : Idx) (p : Bool) : Bool :=
  let h := x.val+1
  let k := y.val+1
  !(legal (a i) (row j f) h && legal (b i) (col j f) k) ||
    (weight p i+weight p j)*h*k ≤ bill p i j f h k+income p i j f h k

theorem tables : ∀ i j : Idx, ∀ f : Bool, ∀ x y : Idx, ∀ p : Bool, test i j f x y p = true := by
  decide


def cut (p : Bool) : Nat := if p then 41 else 40
def rate (p : Bool) : Nat := if p then 40440 else 1050
def rebate (p : Bool) : Nat := if p then 1119664 else 28574
def top (p : Bool) : Nat := if p then 46066176 else 1177029
def limit (i : Idx) : Nat := if i.val=5 then 873 else 25*area i
def share (p : Bool) (i : Idx) := 1800*prize p i / area i
def lhs (p : Bool) (i : Idx) :=
  1800*(rate p*d i+reserve p i)+cut p*share p i
def baseCharge (p : Bool) (i : Idx) (m : Nat) := weight p i*(m-1)
theorem rates : ∀ i : Idx, ∀ p : Bool,
    share p i * area i=1800*prize p i ∧
    prize p i*(limit i-cut p)≤top p := by decide

theorem lines : ∀ i : Idx, ∀ m : Fin 27, ∀ p : Bool,
    m.val*lhs p i ≤ 1800*(m.val*baseCharge p i m.val+rebate p) := by decide
end Price

namespace Ledger
open Price
structure Pair where
  i : Idx
  j : Idx
  flip : Bool
  x : Idx
  y : Idx
  ok1 : legal (a i) (row j flip) (x.val+1) = true
  ok2 : legal (b i) (col j flip) (y.val+1) = true
def claim (p : Bool) (t : Pair) :=
  (weight p t.i+weight p t.j)*(t.x.val+1)*(t.y.val+1)
def charge (p : Bool) (t : Pair) :=
  bill p t.i t.j t.flip (t.x.val+1) (t.y.val+1)
def credit (p : Bool) (t : Pair) :=
  income p t.i t.j t.flip (t.x.val+1) (t.y.val+1)
def flag (t : Pair) : Nat :=
  if different t.i t.j t.flip (t.x.val+1) (t.y.val+1) then 1 else 0

theorem pairBound (t : Pair) (p : Bool) : claim p t ≤ charge p t + credit p t := by
  have := tables t.i t.j t.flip t.x t.y p
  simpa [test,t.ok1,t.ok2,claim,charge,credit] using this

theorem pairs (ts : List Pair) (p : Bool) :
    (ts.map (claim p)).sum ≤ (ts.map (charge p)).sum + (ts.map (credit p)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have := pairBound t p
    simp only [List.map_cons,List.sum_cons]
    omega

structure Cell where
  ids : List Idx
  bounded : ids.length≤26

def need (c : Cell) := (c.ids.map d).sum
def cap (p : Bool) (c : Cell) := (c.ids.map (reserve p)).sum
def ask (p : Bool) (c : Cell) := (c.ids.map (fun i => baseCharge p i c.ids.length)).sum
def base (p : Bool) (c : Cell) := (c.ids.map (share p)).sum
def use (p : Bool) (c : Cell) := (c.ids.map (lhs p)).sum

theorem part (m : Fin 27) (is : List Idx) (p : Bool) :
    m.val*(is.map (lhs p)).sum ≤
      1800*(m.val*(is.map (fun i => baseCharge p i m.val)).sum+is.length*rebate p) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have z := lines i m p
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,
      Nat.add_mul,Nat.one_mul] at *
    omega

theorem convert (is : List Idx) (p : Bool) :
    (is.map (lhs p)).sum =
      1800*(rate p*(is.map d).sum+(is.map (reserve p)).sum)+cut p*(is.map (share p)).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
    unfold lhs
    rw [Nat.mul_add 1800]
    omega

theorem cellBound (c : Cell) (p : Bool) :
    1800*(rate p*need c+cap p c)+cut p*base p c ≤ 1800*(ask p c+rebate p) := by
  by_cases h : 0<c.ids.length
  · have l := part ⟨c.ids.length,by have := c.bounded; omega⟩ c.ids p
    rw [convert] at l
    apply Nat.le_of_mul_le_mul_left _ h
    rw [Nat.mul_left_comm c.ids.length 1800, Nat.mul_add c.ids.length (ask p c)]
    exact l
  · have e : c.ids=[] := List.length_eq_zero_iff.mp (by omega)
    simp [need,cap,ask,base,e]

def demand (cs : List Cell) := (cs.map need).sum

theorem cells (cs : List Cell) (p : Bool) :
    1800*(rate p*demand cs+(cs.map (cap p)).sum)+cut p*(cs.map (base p)).sum ≤
    1800*((cs.map (ask p)).sum + rebate p*cs.length) := by
  induction cs with
  | nil => simp [demand]
  | cons c cs ih =>
    have w := cellBound c p
    simp only [demand,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

structure Rect where
  kind : Idx
  deg : Nat
  bound : deg≤limit kind
def high (p : Bool) (r : Rect) : Nat := if cut p<r.deg then 1 else 0
def cost (p : Bool) (r : Rect) := prize p r.kind*r.deg
def flat (p : Bool) (r : Rect) := prize p r.kind

theorem point (p : Bool) (r : Rect) :
    cost p r ≤ cut p*flat p r+top p*high p r := by
  unfold cost flat high
  rw [Nat.mul_comm (cut p)]
  split
  · have e : r.deg = cut p+(r.deg-cut p) := by omega
    have m := Nat.mul_le_mul_left (prize p r.kind) (Nat.sub_le_sub_right r.bound (cut p))
    have := (rates r.kind p).2
    rw [e,Nat.mul_add,Nat.mul_one]
    omega
  · rw [Nat.mul_zero,Nat.add_zero]
    exact Nat.mul_le_mul_left _ (by omega)

theorem rects (p : Bool) (rs : List Rect) :
    (rs.map (cost p)).sum ≤ cut p*(rs.map (flat p)).sum+top p*(rs.map (high p)).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have := point p r
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

-- These equalities regroup the same incidences. The geometric slot
-- bound is the one inequality supplied here.
structure Data where
  cs : List Cell
  ts : List Pair
  rs : List Rect
  size : cs.length=290472000
  meetings : ∀ p, (cs.map (ask p)).sum = (ts.map (claim p)).sum
  slots : ∀ p, (ts.map (charge p)).sum ≤ (cs.map (cap p)).sum
  partners : ∀ p, (ts.map (credit p)).sum = (rs.map (cost p)).sum
  areas : ∀ p, (cs.map (base p)).sum = 1800*(rs.map (flat p)).sum

def number (g : Data) (p : Bool) := (g.rs.map (high p)).sum

theorem master (g : Data) (p : Bool) :
    rate p*demand g.cs ≤ rebate p*290472000 + top p*number g p := by
  have C := cells g.cs p
  rw [g.meetings,g.areas,g.size,Nat.mul_left_comm (cut p) 1800] at C
  have P := pairs g.ts p
  rw [g.partners] at P
  have := g.slots p
  have := rects p g.rs
  unfold number
  omega

theorem populations (g : Data) (h : 8133216000≤demand g.cs) :
    203844≤number g false ∧ 79803≤number g true := by
  have a := master g false
  have b := master g true
  simp only [rate,rebate,top,Bool.false_eq_true,if_true,if_false] at a b
  omega

theorem robust (g : Data) (K : Int) (h : 168*290472000 ≤ 6*(demand g.cs : Int)+K) :
    (K≤1371027839 → 1≤number g false) ∧ (K≤545432289 → 1≤number g true) := by
  have a := master g false
  have b := master g true
  simp only [rate,rebate,top,Bool.false_eq_true,if_true,if_false] at a b
  omega
end Ledger

end S890

#print axioms S890.Test.denySound
#print axioms S890.Test.cycleCheck
#print axioms S890.Test.lineImpossible
#print axioms S890.Test.oneGap
#print axioms S890.Test.threeColours
#print axioms S890.Test.fourFail
#print axioms S890.Test.twoSound
#print axioms S890.Test.boardsOK
#print axioms S890.Test.closeBoard
#print axioms S890.Count.component
#print axioms S890.Count.sumBound
#print axioms S890.Count.leaves
#print axioms S890.Count.threshold
#print axioms S890.Count.packing
#print axioms S890.Count.suffix
#print axioms S890.Count.terminal
#print axioms S890.Count.ten
#print axioms S890.Count.ceiling
#print axioms S890.Count.allTypes
#print axioms S890.Count.many
#print axioms S890.Price.tables
#print axioms S890.Price.rates
#print axioms S890.Price.lines
#print axioms S890.Ledger.pairBound
#print axioms S890.Ledger.pairs
#print axioms S890.Ledger.part
#print axioms S890.Ledger.convert
#print axioms S890.Ledger.cellBound
#print axioms S890.Ledger.cells
#print axioms S890.Ledger.point
#print axioms S890.Ledger.rects
#print axioms S890.Ledger.master
#print axioms S890.Ledger.populations
#print axioms S890.Ledger.robust

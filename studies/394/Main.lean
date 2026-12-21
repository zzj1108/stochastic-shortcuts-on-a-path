import Std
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

-- audit
#print axioms labels
#print axioms projection
#print axioms gap
#print axioms roundUp
end Study394

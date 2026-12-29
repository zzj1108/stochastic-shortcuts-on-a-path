# A seven-interval certificate for 4532

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the even branch four times the departure endpoint count plus the four degree tails reaches 4532. Only four mixing tests are needed per interval.

## V   Copy incidences and obstructions

Use the tails j13, j16, j19 and j22 of Study 794. Four times s suffices at s at least 1133. Otherwise use the following rows. Each begins with interval endpoints followed by four excluded prefix lengths in threshold order.

       0 1080      61 78 105 152
    1081 1081      61 78 106 153
    1082 1084      61 79 106 154
    1085 1088      62 80 107 156
    1089 1095      62 81 109 159
    1096 1110      64 83 113 167
    1111 1135      67 88 120 180

At each right endpoint t, G of Study 792 is positive and x times its square strictly exceeds the variance term. Twice t plus each length is at most 3250, extending exclusion to the entire interval.

## Why the left endpoint enters

Let l be the left endpoint. The lower bound on s plus each tail in Study 794 increases weakly with s. Substitute l into each maximum. On the first row the four terms are 1171, 1154, 1127 and 1080, summing to 4532.

    4s+j13+j16+j19+j22 >= 4532

The first row cannot extend indefinitely as the allowed number of deletions at degree 22 grows. The certificate makes no claim of attainment.

## Scope of verification

Lean checks the seven groups of right-end exclusions and left-end costs and proves coverage of the required integers.

Perform four signed tests independently at every integer of each interval. The last columns show cost and minimum strict gap.

## Minimum gaps per interval

Perform four signed tests independently at every integer of each interval. The last columns show cost and minimum strict gap.

      left  right    X13  X16  X19  X22    cost     minimum gap
         0   1080     61   78  105  152    4532      4436250000
      1081   1081     61   78  106  153    4532      5170425000
      1082   1084     61   79  106  154    4532      4027348000
      1085   1088     62   80  107  156    4532      2936804000
      1089   1095     62   81  109  159    4533      4449809000
      1096   1110     64   83  113  167    4532     12729236000
      1111   1135     67   88  120  180    4532      6459375000

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P795.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S795
    def test (t x k : Nat) : Prop :=
      let v := 2*t+x
      let G := 3250*(233-4*k)-115*v
      x <= 180  /\  v <= 3250  /\ 
        225*(3250-x)*(3250*(4*t+x)-v*v) < x*(G*G)
    instance (t x k : Nat) : Decidable (test t x k) := by unfold test; 
        infer_instance
    def good (l t a b c d : Nat) : Prop :=
      t <= 1135  /\  test t a 13  /\  test t b 16  /\  test t c 19  /\  test t d 22
          /\ 
      4532 <= max l (1232-a)+max l (1232-b)+max l (1232-c)+max l (1232-d)
    instance (l t a b c d : Nat) : Decidable (good l t a b c d) := by
      unfold good
      infer_instance
    theorem selectRow (s : Nat) (h : s < 1133) :
        exists  l t a b c d, l <= s  /\  s <= t  /\  good l t a b c d := by
      by_cases p : s <= 1080
      * exact <0,1080,61,78,105,152,by omega,p,by decide +kernel>
      by_cases q : s <= 1081
      * exact <1081,1081,61,78,106,153,by omega,q,by decide +kernel>
      by_cases r : s <= 1084
      * exact <1082,1084,61,79,106,154,by omega,r,by decide +kernel>
      by_cases u : s <= 1088
      * exact <1085,1088,62,80,107,156,by omega,u,by decide +kernel>
      by_cases v : s <= 1095
      * exact <1089,1095,62,81,109,159,by omega,v,by decide +kernel>
      by_cases w : s <= 1110
      * exact <1096,1110,64,83,113,167,by omega,w,by decide +kernel>
      exact <1111,1135,67,88,120,180,by omega,by omega,by decide +kernel>
    #print axioms selectRow
    end S795


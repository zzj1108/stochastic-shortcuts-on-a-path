# Internal choices and residual graphs in shortest fillings

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

There are 100000 optimal internal choices on fixed labels, producing exactly 16807 different residual graphs. The two counts have distinct distributions.

## I   Triple representations of one Petersen copy

Each star in Study 805 has two optimal shapes. One face leaves three edges from the omitted vertex. Two faces leave a perfect matching. Complementary choices of two faces yield the same matching.

Thus a star has four three-edge graphs of multiplicity one and three matchings of multiplicity two. Stars share vertices but never edges. Marking the residual edge count by the exponent gives

    choices (6x^2+4x^3)^5       images (3x^2+4x^3)^5

At residual size ten plus h exactly h stars use one face. Each image thus has two to the power five less h preimages. Study 804 completes every selection. These counts distinguish internal face sets before choosing any outside vertices.

## Degrees at a vertex

Every vertex belongs to two stars and receives one or three edges from each. Residual degrees are two, four or six. Each three-edge star adds two degrees at its centre, accounting for the extra h edges.

## Scope of verification

Lean checks the local counts and fifth powers. The program enumerates all choices as actual edge sets.

Count by selection and by distinct edge set and check the preimage count of every residual graph.

## Exact residual sizes

Count by selection and by distinct edge set and check the preimage count of every residual graph.

       size     selections     graphs     preimages
         10           7776        243            32
         11          25920       1620            16
         12          34560       4320             8
         13          23040       5760             4
         14           7680       3840             2
         15           1024       1024             1

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P806.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S806
    theorem count : (4+2*3)^5=100000  /\  (4+3)^5=16807 := by decide
    theorem profile (h m : Nat) (p : h+m=5) :
        3*h+2*m=10+h  /\  h+2*m=10-h  /\ 
        3*h+2*m+(h+2*m)=20 := by omega
    #print axioms count
    #print axioms profile
    end S806


# Three-output cancellation and exceptions on a shortest cut

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For a smaller cut side of size 58, let s be the excess and t the number of outward directions. Four times t plus ten times s reaches 3248.

## IV   Common covers and directed cuts

As in Study 773, X induces a matching. Each point of layer Y is labeled by its two X neighbors and Z misses X. Set s equal to B less 1624. Write f for internal H edges in X and c for H edges crossing X. Count Y-internal H edges centered outside X by a.

Each crossing edge has one off-cut center incidence and each edge counted in a has two. By Study 774 and the number of incidences entering X,

    2a+c <= 2s       3248 <= t+2f+c

## Cancellation by edge class

In the X block of AHA, the matching maps each internal H edge to a distinct pair needing cancellation. A Y edge centered in X joins labels sharing exactly one symbol. One of four combinations is diagonal, leaving at most three pairs. Other Y edges give at most four and crossing edges at most two. Edges touching Z give none.

    f <= 3(B-f)+a-c        3248 <= 4t+8s+c <= 4t+10s

This retains competition between exceptional and crossing edges for the same off-cut budget.

## Scope of verification

Lean checks joint elimination and the exception budget. A separate enumeration computes actual outputs on small label sets.

Enumerate distinct two-element labels by overlap and discard diagonal contributions.

## Principal block output counts for two labels

Enumerate distinct two-element labels by overlap and discard diagonal contributions.

     symbols   overlap    cases   max outputs
           4         0        3             4
           4         1       12             3
           5         0       15             4
           5         1       30             3
           6         0       45             4
           6         1       60             3
           7         0      105             4
           7         1      105             3
           8         0      210             4
           8         1      168             3
           9         0      378             4
           9         1      252             3
          10         0      630             4
          10         1      360             3
          11         0      990             4
          11         1      495             3
          12         0     1485             4
          12         1      660             3

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P837.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S837
    theorem bias (f B c a s t : Nat) (p : B=1624+s)
        (q : 2*a+c <= 2*s) (r : 3248 <= t+2*f+c)
        (u : 4*f+c <= 3*B+a) :
        3248 <= 4*t+8*s+c  /\  3248 <= 4*t+10*s := by omega
    #print axioms bias
    end S837


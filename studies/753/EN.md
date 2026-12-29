# Forced odd pairs at a zero row and a converse reading

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A zero V row copies the direction neighbourhood of every adjacent centre exactly. The full collection of local copies also characterises zero rows.

## I   Transport parity and local cancellation

Fix z and group its nonneighbours by unique centre x. Write L(z,x) for the H row within the group and D(x) for the direction neighbourhood. Study 752 gives the nonedge part of the V row group by group.

    V(z,y)=H(z,y)+D(x,y)       y in N(x) minus z

Since V reads D on edges, a zero row first requires d(z) zero. Thus z lies in none of the direction sets of adjacent centres. No group can omit or add positions.

    V_z=0  iff  d(z)=0 and L(z,x)=D(x) for every x adjacent to z

## The converse needs only remote coordinates

In fact full set equality already excludes D(x,z) since L omits z. Symmetry excludes D(z,x) as well. Edge, nonedge and diagonal coordinates then vanish together.

Let Z collect zero rows. Inside the H angle on N(x), members of Z form an independent set joined completely to D(x). Different centres can be counted together since each odd pair belongs to one centre.

## Scope of verification

Lean checks coordinate recovery and row cancellation from equal readings.

Enumerate two inputs on five and eight labelled positions and count exact copies and spurious equal-weight pairs by direction size.

## Exhaustive grouped recovery

Enumerate two inputs on five and eight labelled positions and count exact copies and spurious equal-weight pairs by direction size.

      n, k     exact    same size only
    5,   0         1                 0
    5,   1         5                20
    5,   2        10                90
    5,   3        10                90
    5,   4         5                20
    5,   5         1                 0
    8,   0         1                 0
    8,   1         8                56
    8,   2        28               756
    8,   3        56              3080
    8,   4        70              4830
    8,   5        56              3080
    8,   6        28               756
    8,   7         8                56
    8,   8         1                 0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P753.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S753
    theorem read (h d : Bool) : (h ^^ d)=false  iff  h=d := by
      cases h <;> cases d <;> decide
    theorem rows {\u03b1 : Type} (h d : \u03b1  ->  Bool) :
        (forall  i, (h i ^^ d i)=false)  iff  h=d := by
      constructor
      * intro a
        exact funext fun i => (read _ _).mp (a i)
      * intro a i
        exact (read _ _).mpr (congrFun a i)
    #print axioms read
    #print axioms rows
    end S753


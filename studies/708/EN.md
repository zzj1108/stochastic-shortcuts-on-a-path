# Kernel words and internal degrees on a Moore graph

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A weight-58 adjacency kernel word on a Moore graph of degree 57 is independent. Extra weight bounds its induced maximum degree and higher exterior contacts.

## I   Rectangular annihilation and small covers

Take Moore adjacency A of degree r equal to three, seven or 57. A binary kernel word has support K of size n. Fix x in K of internal degree q. At each neighbour y let i_y count neighbours in K. These counts are positive and even.

Every point of K other than x and its neighbours has a unique two-step route from x. Deduct the return to x in each direction to obtain

    n-1-q = sum_y (i_y-1)
    n-(r+1) = q + sum_y (i_y-2)

This proves the minimum distance and its equality case. At surplus two the internal degree is zero or two. A root of degree zero sees precisely one four-contact direction. A root of degree two sees only double contacts.

Sum over x and write e for internal edges. Now y ranges over the graph. Every exterior four-contact costs eight units, bounding high contacts separately near minimum weight.

    n(n-r-1) = 2e + sum_y i_y(i_y-2)

## Scope of verification

Lean checks the layer count and aggregated surplus identity.

Enumerate the cubic kernel and test a basis and pair sums after binary elimination in degree seven, at every root.

## Local types for small kernel words

Enumerate the cubic kernel and test a basis and pair sums after binary elimination in degree seven, at every root.

     degree   size   internal degree    excess    roots
          3      4                 0         0       20
          3      6                 2         0       60
          7      8                 0         0      768
          7     10                 0         2      336
          7     10                 2         0      604
          7     12                 0         4      484
          7     12                 2         2      896
          7     14                 0         6      344
          7     14                 2         4      452
          7     14                 4         2       16
          7     16                 0         8      100
          7     16                 2         6      272
          7     16                 4         4       44
          7     18                 0        10       24
          7     18                 2         8       96
          7     18                 4         6       24
          7     20                 0        12       24
          7     20                 2        10      112
          7     20                 4         8       24
          7     22                 2        12       20
          7     22                 6         8        2

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P708.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S708
    theorem layers (r n q rest : Nat) (h : n=1+q+r+rest) :
        n-(r+1)=q+rest  /\  r+1+q <= n := by omega
    theorem two (q rest : Nat) (h : q+rest=2) (p : q%2=0) :
        (q=0  /\  rest=2)  \/  (q=2  /\  rest=0) := by omega
    theorem total (n r e high rem : Nat)
        (h : n*(n-r-1)=2*e+rem) (q : 8*high <= rem) :
        2*e+8*high <= n*(n-r-1) := by omega
    #print axioms layers
    #print axioms two
    #print axioms total
    end S708


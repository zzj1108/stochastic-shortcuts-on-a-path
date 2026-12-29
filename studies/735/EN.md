# Exact covariance of two neighbour counts

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

When the centres of Study 734 are the second target, their defining threshold bounds the mixed quadratic term.

## IV   Spectra and boundaries in the even branch

Let A be host adjacency and n equal 3250. Let S be the departure endpoints and q the image of their indicator under A. Let C consist of points with q at least 57 minus k and a count neighbours in C. Use s,c for sizes, i for intersection and t for arcs from C into S.

    A^2 = 56I - A + J             sum q a = 56i - t + sc

This classifies two-step walks. Equal endpoints have 57 intermediates, adjacent endpoints none, and the others one each. An edge inside the intersection contributes both arcs to t.

## Cancellation after centring

Subtract the respective means and use stars for the results. The principal terms in the product nearly cancel, leaving one copy of sc.

    n <q*,a*> = n(56i-t) + sc <= [n(k-1)+s]c

Use i at most c and t at least the threshold times c. Each centre outside S saves a further 56n. No nesting assumption enters.

## Scope of verification

Lean checks the cleared identity and its upper estimate.

In the degree three and seven models compare column products with intersection and oriented-edge counts.

## Cross terms in two known graphs

In the degree three and seven models compare column products with intersection and oriented-edge counts.

       d    s    k    c   overlap   arcs    centred*n
       3    5    1    6         1     13          -80
       3    6    1    7         3     16          -58
       3    7    1    9         6     21          -27
       3    8    1    9         7     23          -18
       3    9    1   10         9     27            0
       7   25    1    0         0      0            0
       7   25    3   25         0    125        -5625
       7   25    5   50        25    175            0
       7   32    1    8         5     54         -944
       7   32    3   35        17    179        -2730
       7   32    5   50        32    224            0
       7   39    1   15        14    103         -365
       7   39    3   50        39    273            0
       7   39    5   50        39    273            0
       7   46    1   47        45    307          312
       7   46    3   50        46    322            0
       7   46    5   50        46    322            0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P735.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S735
    theorem covar (i t c kc sc z : Int)
        (h : z = 3250*(56*i-t+sc)-57*57*sc)
        (e : 57*c-kc <= t) :
        z + 3250*56*(c-i) <= 3250*(kc-c)+sc := by omega
    #print axioms covar
    end S735


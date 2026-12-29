# A weight-two row needs an extra active neighbor

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions and a common partner pair for all weight-two rows, each such row requires two positions outside the partners and their outer neighborhoods.

## II   Overlaps and odd corrections

Assume nonempty H and zero D. A light vertex x has H partners y and z. Even angle degrees give a common centre a for x, y and z, so y and z are nonadjacent. Suppose all light vertices have this same pair. They all neighbor a.

At x,y the HA term vanishes since y is adjacent neither to itself nor to z. As AH plus HA equals H, the AH entry is one. There is an active neighbor b of x forming an H pair with y. It cannot be a since a neighbors y.

## Three disjoint parts

Each light vertex and its b lie outside the two partners and their neighborhoods with a removed. For b this follows because x and each partner have only a as common neighbor. No b neighbors a, so none is light. Two light vertices sharing b would create a quadrilateral.

The cross constraint of Study 656, or the x column of AH directly, makes all 56 other neighbors of each partner active. With l light vertices,

    u >= 2+2(56)+l+l = 114+2l

## Scope of verification

Lean checks the projection reading and the post-injection cardinality inequality. Geometric disjointness is shown in the text.

Enumerate nonadjacent partners and other neighbors of their centre. Verify avoidance of both partner neighborhoods off the centre.

## Centre exclusion in known models

Enumerate nonadjacent partners and other neighbors of their centre. Verify avoidance of both partner neighborhoods off the centre.

     degree    triples   branch size    collisions
          3         30             2             0
          7       5250             6             0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P819.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S819
    theorem force (h p : Bool) (a : (h ^^ p)=true) (b : p=false) :
        h=true := by cases h <;> cases p <;> simp_all
    theorem inject (u l b : Nat) (h : l <= b)
        (a : 2+2*56+l+b <= u) : 114+2*l <= u := by omega
    #print axioms force
    #print axioms inject
    end S819


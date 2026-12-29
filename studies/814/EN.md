# A separated triple determines its Petersen copy

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Distinct induced Petersen copies cannot both contain a separated triple. They share at most five nonedges and equality forces a pentagon.

## II   Overlaps and odd corrections

A pair of shared nonneighbors forces its unique centre into both copies. Hence the intersection is closed under taking centres. With the lexicographic numbering of Study 802 every separated triple relabels to zero, one and two. Their three centres are nine, eight and six.

Further centre operations on these six vertices recover all ten. A separated triple therefore lies in at most one copy.

## Remaining closed sets

A nonempty closed set induces a connected graph of diameter at most two. A vertex of degree three brings all its neighbors. Adding any remote vertex gives a separated triple with the two neighbors on other branches, since their unique centre is the root. A proper closed set of this kind is just the star.

At maximum degree two only short paths and a pentagon remain. The pentagon gives the maximum of five nonedges, limiting losses from repeated copy incidences.

## Scope of verification

Lean propagates closure from a labeled triple. The full intersection types are classified in the text and enumerated by code.

Enumerate 1023 proper subsets, retaining those closed under taking common neighbors and grouping by internal nonedges.

## Proper closed sets on ten vertices

Enumerate 1023 proper subsets, retaining those closed under taking common neighbors and grouping by internal nonedges.

       size     nonedges     closed sets    max independent
          0            0               1                  0
          1            0              10                  1
          2            0              15                  1
          3            1              30                  2
          4            3              10                  3
          5            5              12                  2

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P814.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S814
    theorem close (b : Fin 10  ->  Prop)
        (a : b 0) (c : b 1) (d : b 2)
        (p : b 0  ->  b 1  ->  b 9) (q : b 0  ->  b 2  ->  b 8)
        (r : b 1  ->  b 2  ->  b 6) (s : b 8  ->  b 9  ->  b 0)
        (u : b 0  ->  b 6  ->  b 7)
        (v : b 1  ->  b 8  ->  b 5)
        (w : b 2  ->  b 9  ->  b 4)
        (x : b 4  ->  b 5  ->  b 3) :
        b 3  /\  b 4  /\  b 5  /\  b 7  /\  b 8  /\  b 9  /\  b 6 := by
      have h := p a c
      have k := q a d
      have y := r c d
      exact <x (w d h) (v c k),w d h,v c k,u (s k h) y,k,h,y>
    #print axioms close
    end S814


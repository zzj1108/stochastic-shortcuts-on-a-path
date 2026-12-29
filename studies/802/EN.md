# Admissible triples inside a Petersen copy

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The thirty nonedges inside an induced Petersen copy partition into five complete graphs of order four. The separated triples inside are precisely their twenty triangular faces.

## I   Triple representations of one Petersen copy

Label the vertices of an induced Petersen copy C by pairs of a five-element set. Adjacency is disjointness. Each pair of distinct nonadjacent vertices has a unique common neighbor in the host. The complement of the union of its two labels already provides that neighbor inside C.

The labels of a nonedge meet at a unique element i. The four labels containing i form a star with all six pairs nonadjacent. Two stars meet at just one vertex, giving five disjoint sets of six pairs.

## Two kinds of independent triples

Write the first two labels as ab and ac. A third label missing a must equal bc. The three labels cover three elements, leaving a pair which is their common neighbor. A third label containing a gives a union of size four with no internal common neighbor. An external common neighbor would duplicate the centre of the first pair.

    independent triples = 10 centered + 5 times 4 separated

Thus a triple paying for three nonedges of C must stay in one star. A separated triple with exactly two vertices in C pays for just one. This distinction drives the boundary problem of Study 801.

## Scope of verification

Lean uses masks on ten labels to check unique stars and classify independent triples. The host interpretation uses uniqueness of a common neighbor.

Search common neighbors of independent triples directly using disjointness. Verify assignment of all six edges in each star.

## A check on five labels

Search common neighbors of independent triples directly using disjointness. Verify assignment of all six edges in each star.

       label    vertices    nonedges     faces     centered
           0           4           6         4           10
           1           4           6         4           10
           2           4           6         4           10
           3           4           6         4           10
           4           4           6         4           10

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P802.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S802
    def mask (i : Fin 10) : Nat := [3,5,9,17,6,10,18,12,20,24][i.val]!
    def meet (i j : Fin 10) := mask i &&& mask j
    theorem star : forall  i j : Fin 10, i != j  ->  meet i j != 0  -> 
        meet i j = 1  \/  meet i j = 2  \/  meet i j = 4  \/ 
          meet i j = 8  \/  meet i j = 16 := by decide +kernel
    theorem splitThree : forall  i j k : Fin 10,
        i != j  ->  i != k  ->  j != k  ->  meet i j != 0  ->  meet i k != 0  ->  
        meet j k != 0  -> 
        ((meet i j &&& mask k) = 0  iff 
          (List.finRange 10).any (fun a => meet a i == 0 && meet a j == 0 && meet a
         k == 0) = true) := by decide +kernel
    #print axioms star
    #print axioms splitThree
    end S802


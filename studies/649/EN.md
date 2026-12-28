# Common centers of light columns and a four-vertex forest constraint

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Under parity agreement of swaps and even counts, suppose the nonedge copy parity matrix Z is nonzero with active support at most 259. Then the Petersen count P is at least 102, with stronger bounds in the presence of light columns. We study the partners of all light columns together.

## 1   Light and heavy columns

In the hypothetical degree-57 Moore graph of diameter two let U be the active row set of Z and u its size. Let k(x) be the column weight and t(x) the number of copies through x. Studies 647 and 648 give

    u >= 102       u >= 1+k(58-k)        k <= 6t

For u at most 216, a positive even k is either two or at least 56, since even weight 54 gives product 216. From 217 to 259 the alternatives are two or four, or at least 54. Call the small weights light and the remaining active columns heavy.

A light vertex costs at least four copies. One copy gives six remote points. Two remote sets overlap in at most two. With three copies the number of odd points is at least eighteen minus twice the sum of three pairwise intersections, hence at least six by the closure lemma of Study 640.

## 2   All partners fit inside four vertices

Assume a light column exists and let W be the union of their supports. By Study 647 each member of W has at least D neighbors in U, where D is 56 in the lower range and 54 in the upper range. Any five members would have internal neighborhoods intersecting pairwise in at most one point.

    u >= 5D - 10 >= 260

Thus W has two to four vertices. By girth five it induces a forest with at least two vertices of forest degree at most one, counting isolated vertices as well.

## 3   Why a low-degree hub sees at most three light neighbors

Fix such a low-degree b and a light neighbor x. Since Z vanishes on edges, the support of column x avoids b. Evenness within each branch supplies a pair c,d in W without b, sharing a center a with x. This center is uniquely determined by c,d.

If a were b then b would have two forest neighbors c,d. Hence x is a common neighbor of distinct points a,b. Each unordered pair c,d generates at most one x and at most three pairs are available. Arbitrary choices in case of ties still give an injection.

## 4   Heavy columns from two ends

Choose two low-degree vertices of the forest. Each has at least D minus three heavy neighbors, and these sets overlap at most once. For the number h of heavy columns this gives

    h >= 2(D-3)-1

A light column in the lower range forces u at least 115 by Study 647. In the upper range u is at least 217. Apply heavy costs ten and nine respectively, with light cost four.

    10P >= 4u + 6h >= 4(115) + 6(105) = 1090
    10P >= 4u + 5h >= 4(217) + 5(101) = 1373

The corresponding bounds on P are 109 and 138. With only heavy columns the lower range gives P at least 102 directly. In the upper range ten times P is at least nine times 217.

## 5   Boundary and checks

The cutoff 259 comes from packing five neighborhoods. At five vertices a pentagon can occur and the forest argument no longer transfers automatically. The program enumerates every labelled forest on two through four vertices and both budget ranges.

Lean checks weight intervals, forest degree sums, heavy neighbors and incidence costs. The injection from branch parity and the overlap restrictions are proved above.

## Forests on the hub set

Labelled enumeration. Last column bounds light neighbors at a hub of degree at most one.

      m  edges   leaves    graphs    pairs
      2      0        2         1        0
      2      1        2         1        0
      3      0        3         1        1
      3      1        3         3        1
      3      2        2         3        1
      4      0        4         1        3
      4      1        4         6        3
      4      2        3        12        3
      4      2        4         3        3
      4      3        2        12        3
      4      3        3         4        3

## Charging two hubs

Refinement by support and hub count. Necessary conditions only.

       u    m     d   light   heavy    P floor
     115    2    56      0     111       113
     150    2    56      0     111       127
     180    2    56      0     111       139
     216    2    56      0     111       153
     115    3    56      1     109       112
     150    3    56      1     109       126
     180    3    56      1     109       138
     216    3    56      1     109       152
     115    4    56      3     105       109
     150    4    56      3     105       123
     180    4    56      3     105       135
     216    4    56      3     105       150
     217    2    54      0     107       141
     235    2    54      0     107       148
     250    2    54      0     107       154
     259    2    54      0     107       158
     217    3    54      1     105       140
     235    3    54      1     105       147
     250    3    54      1     105       153
     259    3    54      1     105       157
     217    4    54      3     101       138
     235    4    54      3     101       145
     250    4    54      3     101       151
     259    4    54      3     101       155

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P649.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S649
    theorem fiveHubs (u s : Nat) (h : 5*54 <= s)
        (j : s <= u+10) : 260 <= u := by omega
     
    theorem leaves (m tot a : Nat) (h : 2 <= m)
        (j : a <= m) (k : tot <= 2*(m-1))
        (l : 2*(m-a) <= tot)
        (nontrivial : a = 1  ->  2*(m-a) < tot) : 2 <= a := by omega
     
    theorem localBudget (q l h : Nat) (deg : 54 <= q)
        (split : q = l+h) (bound : l <= 3) : 51 <= h := by omega
     
    theorem overlap (h x y u p : Nat) (a : 51 <= x)
        (b : 51 <= y) (c : x+y <= h+1)
        (d : 217 <= u) (cost : 9*h + 4*(u-h) <= 10*p) :
        138 <= p := by omega
     
    theorem small (h x y u p : Nat) (a : 53 <= x)
        (b : 53 <= y) (c : x+y <= h+1) (d : 115 <= u)
        (cost : 10*h+4*(u-h) <= 10*p) : 109 <= p := by omega
     
    theorem weights : forall  i : Fin 24,
        312 <= (2*i.val+6)*(58-(2*i.val+6)) := by decide +kernel
     
    theorem multiplicity (k t : Nat) (light : k <= 4)
        (one : t = 1  ->  k = 6) (two : t = 2  ->  8 <= k)
        (three : t = 3  ->  6 <= k) (pos : t > 0) : 4 <= t := by omega
    #print axioms fiveHubs
    #print axioms leaves
    #print axioms localBudget
    #print axioms overlap
    #print axioms small
    #print axioms weights
    #print axioms multiplicity
    end S649


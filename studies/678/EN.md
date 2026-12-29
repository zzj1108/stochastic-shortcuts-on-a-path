# Two-layer neighbor accounting excludes nonzero odd counts through 720

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

We improve the odd-table threshold of Study 665 from 464 to 722. The two-layer expansion of the exterior direction graph retains both the lightest neighbor degree and the first layer's surplus. The larger of two independent costs is at least 726 against an available 720.

## 1   From a cover of one graph to another cancellation

Suppose the odd-table graph H has a positive edge count B at most 720. Study 677 gives a cover W of size w at most 19. Write L for its complement. The direction matrix D restricts AH to host edges. The cut argument of Study 660 needs at least 1425 tables for a nonzero cut, equally by charging H endpoints. Thus D is symmetric.

Let J be induced by D on L. Both directions of each J edge require an H cross edge. Its endpoint in L and unique center determine the charged direction. Thus if J has h edges then twice h is at most B.

By Study 655 the left side below vanishes on pairs outside the closed neighborhood of W. Every active point of J has a W neighbor, so the identity term on the right drops out on these rows and active columns.

    H+AH+HA=(I+A)D(I+A)       T J T^t=0

Here T is the restriction of A to those rows and columns. Each column loses at most w positions, giving distance at least 58 minus w. Each J neighbor of an active x needs a W neighbor. These chosen points are distinct and nonadjacent to x by quadrangle and triangle exclusion. Vertex x needs its own W neighbor too, so maximum degree in J is at most 18.

## 2   A lightest neighbor controls the second layer

If J is nonempty take a root of minimum positive degree d. Let l be the smallest degree among the d first-layer vertices. Study 661 gives the first cost below. Each first-layer point supplies at least l minus one new vertices, all distinct by triangle and quadrangle exclusion.

    2h >= (39-d)(39-l)+l
    2h >= d(1+dl)+d(l-d)

The second inequality first counts d at each of at least one plus dl active points and raises every first-layer contribution to l. The increment counts only a degree difference. Losing it weakens the threshold.

## 3   Finite minimum and vanishing

Over d from one to 18 and l between d and 18, the minimum of the larger lower bound is 726 at d six and l eighteen. The product costs 711 there and the tree costs 726. Thus J is empty.

Consequently W covers H and D. Common-cover rigidity in Study 665 gives zero H, a contradiction. As B is even its positive values start at 722 or higher. The auxiliary degree cost 726 cannot be transferred directly to the final threshold.

## 4   Checks

Lean verifies tree accounting, distance reduction, all ordered degree choices and even rounding. The program scans cover sizes and shows this estimate is insufficient at twenty. Restriction and rigidity rely on Section 1 and Studies 663 to 665.

## Necessary costs by cover size

The last row goes beyond nineteen to expose the limit of this numerical certificate.

       w    g    d    l    tree    prod   floor
       2   56    1    1       2    3026    3026
       3   55    2    2      10    2811    2811
       4   54    3    3      30    2604    2604
       5   53    4    4      68    2405    2405
       6   52    5    5     130    2214    2214
       7   51    6    6     222    2031    2031
       8   50    7    7     350    1856    1856
       9   49    8    8     520    1689    1689
      10   48    9    9     738    1530    1530
      11   47   10   10    1010    1379    1379
      12   46   10   11    1120    1271    1271
      13   45    9   12    1008    1200    1200
      14   44    9   13    1098    1098    1098
      15   43    8   14     952    1029    1029
      16   42    7   15     798     960     960
      17   41    7   16     854     866     866
      18   40    6   17     684     799     799
      19   39    6   18     726     711     726
      20   38    5   19     550     646     646

## Every minimum degree at the boundary

Combine surplus neighbor degrees with the two-level tree.

       d     l    prod    tree   floor     gap
       1    18     816      36     816      96
       2    18     795     106     795      75
       3    18     774     210     774      54
       4    18     753     348     753      33
       5    18     732     520     732      12
       6    18     711     726     726       6
       7    15     783     798     798      78
       8    12     849     808     849     129
       9    10     880     828     880     160
      10    10     851    1010    1010     290
      11    11     795    1342    1342     622
      12    12     741    1740    1740    1020
      13    13     689    2210    2210    1490
      14    14     639    2758    2758    2038
      15    15     591    3390    3390    2670
      16    16     545    4112    4112    3392
      17    17     501    4930    4930    4210
      18    18     459    5850    5850    5130

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P678.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S678
    def productCost (d l : Nat) := (39-d)*(39-l)+l
    def treeCost (d l : Nat) := d*(1+d*l)+d*(l-d)
    theorem tree (s d l total : Nat)
        (a : 1+d*l <= s) (b : s*d + d*(l-d) <= total) :
        treeCost d l <= total := by
      unfold treeCost
      have h := Nat.mul_le_mul_left d a
      rw [Nat.mul_comm s d] at b
      have v : d*(l-d) <= d*l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    theorem comparison (d l g : Nat) (a : 39 <= g) :
        productCost d l <= (g-d)*(g-l)+l := by
      exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le_sub_right a d)
        (Nat.sub_le_sub_right a l)) l
    theorem scan : forall  i j : Fin 18,
        let d := i.val+1
        let l := j.val+1
        l < d  \/  726 <= productCost d l  \/  726 <= treeCost d l := by decide 
        +kernel
    theorem impossible (d l total : Nat)
        (a : 1 <= d) (b : d <= l) (c : l <= 18)
        (p : productCost d l <= total) (t : treeCost d l <= total)
        (cap : total <= 720) : False := by
      have r := scan <d-1,by omega> <l-1,by omega>
      change l-1+1 < d-1+1  \/  726 <= productCost (d-1+1) (l-1+1)  \/ 
        726 <= treeCost (d-1+1) (l-1+1) at r
      rw [Nat.sub_add_cancel a,Nat.sub_add_cancel (show 1 <= l by omega)] at r
      omega
    theorem nextEven (b : Nat) (h : b%2=0) (x : 720 < b) : 722 <= b := by omega
    #print axioms tree
    #print axioms comparison
    #print axioms scan
    #print axioms impossible
    #print axioms nextEven
    end S678


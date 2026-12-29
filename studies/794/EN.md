# Four degree tails from boundary rank

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the even branch every excluded deletion prefix bounds a degree tail. Four such bounds can be added because they use a common endpoint set.

## V   Copy incidences and obstructions

Let r(v) count incident departures from 1540, s count positive degrees and j(k) count degrees at least k. Write X for a prefix length excluded by Study 792. Suppose s is at most 1135, X at most 180 and k at least 13.

By Study 793 the terminal subgraph E is connected. Study 672 makes Q less an actual ratio times G vanish inside E. Order the complement before E. The first s plus x rows contribute at most their number to rank, where x below X counts extra deletions. Remaining rows are supported only on columns indexed by nonzero boundary rows.

## Distinct partners

For a nonzero boundary entry from v to w in E, apply commutation at each internal neighbor z of w. Uniqueness of common neighbors forces another neighbor of z to form a departure with v. Distinct z give distinct partners. There are at most j(k) such rows. Study 788 gives

    1231 <= rank <= s+x+j(k)       s+j(k) >= max(s,1232-X)

Summation counts thresholds crossed per vertex. A vertex can occur in all four tails and the sets need not be disjoint.

## Scope of verification

Lean deduces tail bounds and their sum from the rank interval and prefix lengths. The boundary matrix argument is textual.

Use the four failing lengths at 1080 from Study 792. List required tail sizes and total costs for smaller endpoint sets.

## Four contributions at fixed deletion caps

Use the four failing lengths at 1080 from Study 792. List required tail sizes and total costs for smaller endpoint sets.

         s      j13     j16     j19     j22     total
      1020     151     134     107      60      4532
      1025     146     129     102      55      4532
      1030     141     124      97      50      4532
      1035     136     119      92      45      4532
      1040     131     114      87      40      4532
      1045     126     109      82      35      4532
      1050     121     104      77      30      4532
      1055     116      99      72      25      4532
      1060     111      94      67      20      4532
      1065     106      89      62      15      4532
      1070     101      84      57      10      4532
      1075      96      79      52       5      4532
      1080      91      74      47       0      4532

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P794.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S794
    theorem tailBound (s j x h R X : Nat) (a : x < X) (b : h <= j)
        (c : 1231 <= R) (d : R <= s+x+h) :
        max s (1232-X) <= s+j := by omega
    theorem combine (s l a b c d i j k u : Nat) (p : l <= s)
        (A : max s (1232-a) <= s+i) (B : max s (1232-b) <= s+j)
        (C : max s (1232-c) <= s+k) (D : max s (1232-d) <= s+u) :
        max l (1232-a)+max l (1232-b)+max l (1232-c)+max l (1232-d)
          <= 4*s+i+j+k+u := by
      have q (x : Nat) : max l x <= max s x := Nat.max_le.mpr
        <Nat.le_trans p (Nat.le_max_left s x),Nat.le_max_right s x>
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (q _) (q _)) (q _)) (q _))
          (Nat.le_trans (Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add A B) C) D) (by omega))
    #print axioms tailBound
    #print axioms combine
    end S794


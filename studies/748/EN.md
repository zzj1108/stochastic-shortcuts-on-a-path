# A thirty-vertex cover constraint on pentagon costs

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At 165 to 318 active vertices with zero directions, the cover floor forces enough heavy columns outside a pentagon to give at least 126 copies plus odd corrections.

## V   Corrections and Petersen counts

Suppose H is nonempty and directions vanish. Light columns weigh two below size 221, then two or four through 318. Others weigh at least 56 and 54 respectively by Study 696. Charge light columns four, heavy columns ten and nine respectively, from actual or reserved units of Study 699. Budget is ten times the sum of P and m.

Take W to be the union of H neighbours of light vertices. Together with all heavy vertices outside W it covers H. By Study 665 this takes at least 30 vertices. Neighbourhood unions bound W by five through 287 and six through 318. From 288 there are at least 24 heavy vertices and cost at least 1272.

## Forests and pentagons

Through 220 the cap on W is four. Through 287 in a forest, Study 699 discounts three or six light neighbours at two low-degree vertices, giving at least 105 and 95 heavy vertices in the two ranges. No light vertices is immediate. Costs reach 1290 and 1359 respectively.

Otherwise W is a pentagon. By Study 699 size is at least 265. If exterior light columns use fewer than five partners, at least 45 vertices are heavy, costing at least 1285. With all partners used u is at least 275. Write l and h for exterior light and heavy counts, T for cycle incidences. Exterior light columns weigh only two.

    4l+9h+T <= 10P+9m       2l <= 6T+2m
    30(P+m) >= 13(l+h)+14h >= 13(270)+14(25)

The final 25 comes from the cover. Exterior heavy columns cannot all be omitted. This branch alone requires at least 129.

## Scope of verification

Lean checks the interval budgets for forests, pentagons and covers.

Check every size in each applicable range and display transition endpoints.

## Pointwise costs in four regimes

Check every size in each applicable range and display transition endpoints.

      size     regime      h floor      out kept    cost floor x10
       165     forest          105             0           1290
       220     forest          105             0           1510
       221     forest           95             0           1359
       264     forest           95             0           1531
       265     forest           95             0           1535
       265    partial           45             0           1285
       274     forest           95             0           1571
       274    partial           45             0           1321
       275     forest           95             0           1575
       275    partial           45             0           1325
       275       full           25            25           1287
       287     forest           95             0           1623
       287    partial           45             0           1373
       287       full           25            25           1339
       288      cover           24            24           1272
       318      cover           24            24           1392

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P748.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S748
    def Cases (u P m : Nat) : Prop :=
      (165 <= u  /\  4*u+6*105 <= 10*(P+m))  \/ 
      (221 <= u  /\  4*u+5*95 <= 10*(P+m))  \/ 
      (265 <= u  /\  4*u+5*45 <= 10*(P+m))  \/ 
      (288 <= u  /\  4*u+5*24 <= 10*(P+m))  \/ 
      (exists  l h T : Nat, 275 <= u  /\  u=l+h+5  /\  25 <= h  /\ 
        4*l+9*h+T <= 10*P+9*m  /\  2*l <= 6*T+2*m)
    theorem endgame (u P m : Nat) (c : Cases u P m) : 126 <= P+m := by
      rcases c with a|a|a|a|<l,h,T,a,b,c,d,e> <;> omega
    #print axioms endgame
    end S748


# Unique kernel extensions across a cover

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For any cover of size w below g, each crossing column outside the cover has a unique extension to a full kernel word. The extension also controls overlaps in the principal block.

## I   Rectangular annihilation and small covers

Use T and J of Study 701. Let W be any cover and L its complement. Each i in W has at least g minus w rows meeting W just in i, since each other column blocks at most one hit. These private rows may also hit L.

Read TJ at such a row to get a kernel word K_i. On L this is row i of J since L spans no edge. Two readings differ only on W, too short for a nonzero kernel word of weight at least g. The reading is unique. A nonempty crossing row therefore weighs at least g minus w.

## Recovering the principal block

Apply bilateral annihilation to private rows for i and j. Their external parts have zero pairing. Each cross term is the corresponding reading plus the original edge, which consequently occurs three times.

    J(i,j)=K_i(j)+K_j(i)   over F2

Stack the words as rows of K and let P embed the W coordinates. This gives a global decomposition. Conversely arbitrary kernel rows in the formula ensure annihilation, parametrizing solutions for a fixed cover before applying Moore nonedge restrictions.

    J = P K + K^t P^t

## Scope of verification

Lean checks binary coordinate cancellation and the short-support uniqueness implication.

On complete-graph incidence matrices enumerate graphs through six vertices, testing annihilation, principal recovery and extension.

## Small rectangular extension tests

On complete-graph incidence matrices enumerate graphs through six vertices, testing annihilation, principal recovery and extension.

      g    admissible J    proper covers    private rows
      2               2                4               4
      3               4               18              36
      4               8               64             216
      5              16              210            1080
      6              32              664            4860

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P702.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S702
    theorem recover (a b c : Bool) (h : (a ^^ b ^^ c)=false) :
        ((a ^^ b) ^^ (a ^^ c)) = a := by
      cases a <;> cases b <;> cases c <;> simp_all
    theorem uniqueWord (g w : Nat) (v : List Bool)
        (dist : v != []  ->  g <= v.length) (outside : v.length <= w)
        (small : w < g) : v=[] := by
      cases v with
      | nil => rfl
      | cons x xs =>
        have u := dist (by simp)
        omega
    theorem crossing (g w i l : Nat) (a : i <= w)
        (b : g <= i+l) : g-w <= l := by omega
    #print axioms recover
    #print axioms uniqueWord
    #print axioms crossing
    end S702


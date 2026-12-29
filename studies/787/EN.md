# A determinant bound with zero factors restored

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For the root-seven residual spectrum we combine lattice divisibility with a real pointwise bound. Each zero of the shift supplies 417 additional units.

## IV   Spectral constraints on even tables

Sum over the r residual dimensions of Study 783. Write h for the multiplicity of minus six and a for the binary nullity left after removing cubic packets and minus six. Study 782 gives a nonnegative a. Take logarithms only for nonzero shifts.

    a=1520-2k-h        J=sum_{x != -6} (u(x)^2+24(x+6)^2)
    J >= 2800(r-h)+4374 log abs(det) >= 2800(r-h)+3024a

The first inequality uses Studies 785 and 786. The second uses the restricted lattice determinant and the bound 56 over 81 for log two. Individual logarithms can be negative, making the order of aggregation essential. The empty product is one.

## Restoring every multiplicity

At minus six the polynomial u is 79 and the translated term vanishes. The original integral moments therefore satisfy the following. J itself is integral by subtracting 6241h from a combination of those moments.

    S+24T = J+6241h >= 2800r+3024(1520-2k)+417h

Dropping the final term leaves a uniform linear constraint. Even if all residual roots are minus six no division by zero occurs.

## Scope of verification

Lean combines the integer bounds after splitting off the zeros. The lattice and logarithm arguments are given in Studies 781, 782, 785 and 786.

Fix a multiplicity pair under test and vary the multiplicity of minus six. The last column compares the total to the baseline with zero surplus discarded.

## Cost of zero factors

Fix a multiplicity pair under test and vary the multiplicity of minus six. The last column compares the total to the baseline with zero surplus discarded.

           h    exponent       nonzero       at zero      surplus
           0         926       6244224             0            0
           1         925       6238400          6241          417
           2         924       6232576         12482          834
           8         918       6197632         49928         3336
          64         862       5871488        399424        26688
         128         798       5498752        798848        53376
         256         670       4753280       1597696       106752
         512         414       3262336       3195392       213504
         925           1        857024       5772925       385725
         926           0        851200       5779166       386142

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P787.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S787
    theorem restore (k r h a J S T : Int) (p : 0 <= h)
        (e : 2*k+h+a=1520) (w : 2800*(r-h)+3024*a <= J)
        (z : S+24*T=J+6241*h) :
        2800*r+3024*(1520-2*k)+417*h <= S+24*T  /\ 
        2800*r+3024*(1520-2*k) <= S+24*T := by omega
    #print axioms restore
    end S787


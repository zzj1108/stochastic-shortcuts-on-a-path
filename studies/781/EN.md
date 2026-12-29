# Residual spectra and integral subspaces for even tables

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Removing kernel eigenvalues from signed adjacency leaves an integral representation whose binary nullity can be read from the characteristic polynomial.

## IV   Spectral constraints on even tables

Assume every e even and take the real signed adjacency G of Study 681. In the mixed-spectrum analysis through Study 789 assume G symmetric. Modulo two it becomes host adjacency A. Study 670 gives

    chi_G(t) mod 2 = t^1520 (t+1)^1730
    A^2+A=J           A(A+I)^2=0

Use AJ equal to J. In particular if the square kills a vector then A already kills it since A cubed equals A. The same holds on any invariant subspace, so zero has no longer Jordan chains.

## A lattice that embeds after reduction

For a rational G-invariant subspace U take its integer points L. Clearing denominators shows L spans U. If twice an integer vector lies in L then so does the vector, hence L modulo twice L embeds in the ambient reduction. An integer basis of L gives an integral restriction.

Thus algebraic multiplicity at zero for the reduced restriction equals its nullity. The argument is specific to zero. Blocks of length two may occur at one.

## Scope of verification

Lean checks kernel stabilisation under the binary operator relation. The lattice and characteristic polynomial arguments are in the text.

Enumerate every binary matrix of order three and compare iterated kernels after filtering by the operator identity.

## Nullity versus algebraic multiplicity

Enumerate every binary matrix of order three and compare iterated kernels after filtering by the operator identity.

     dimension    nullity      matrices   growing kernels
             3          0            22               0
             3          1           112               0
             3          2            28               0
             3          3             1               0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P781.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S781
    theorem stable {\u03b1 : Type} (T : \u03b1  ->  \u03b1) (o : \u03b1) (a : T 
        o=o)
        (h : forall  x, T (T (T x))=T x) (x : \u03b1) (e : T (T x)=o) :
        T x=o := by rw [<- h x,e,a]
    theorem step {\u03b1 : Type} (T : \u03b1  ->  \u03b1) (o : \u03b1) (a : T o=o)
        (h : forall  x, T (T (T x))=T x) (x : \u03b1) : T (T x)=o  iff  T x=o :=
      <stable T o a h x,fun p => by rw [p,a]>
    #print axioms stable
    #print axioms step
    end S781


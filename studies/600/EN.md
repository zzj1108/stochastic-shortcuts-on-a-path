# 600　Recovering a pentagon colouring from its union

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### A common object for comparison

Consider two balanced colour-preserving pentagon models of study 593 on the same hypothetical degree-57 Moore graph of diameter two. Require the same rim set R. Write B and B′ for the unions of the five monochromatic far blocks, initially requiring each union to have at least 536 points.

> **If the symmetric difference of B and B′ has size less than 90, the unions coincide and the colourings agree up to a permutation. Equivalently inequivalent colourings share at most 505 monochromatic far vertices.**

### Equality of the unions

Study 593 forces both union sizes to equal 550. By study 594 both indicators obey the modular eigenvalue equation. Subtraction gives

    d = B−B′ ,       Ad ≡ 2d   (mod 5) .

The values of d are zero and ±1. Its modular support is precisely the symmetric difference. By study 581 a support smaller than 90 forces d to vanish.

## Why equal sets recover colour labels

### An occupied intersection is large

Let x belong to Wᵢ in the first colouring and W′ⱼ in the second. Its ten neighbours in B all lie in Pᵢ. Since B=B′ they all lie in P′ⱼ as well. Study 599 therefore gives

    |Wᵢ ∩ W′ⱼ| ≥ 3+4·10 = 43 .

Should Wᵢ meet a second class of the other colouring, it would contain at least 86 points, contradicting its size 55. Thus Wᵢ lies in W′ⱼ. Equal sizes force equality. Since every class is nonempty the five matched classes are distinct, yielding a permutation.

### Far blocks follow the same permutation

The common rim determines the core by AR=50C−3R+5. Thus the far set F agrees, as does Q=F−B. Cancelling identical terms in the following equation gives Pᵢ=P′ⱼ.

    AWᵢ = 11C + 2Wᵢ + 5Pᵢ + Q

## Correction radius and limits

### Uniqueness from symmetric difference

For two sets of size 550 the symmetric difference has size 1100 minus twice their intersection size. For colourings inequivalent under relabelling the distance is at least 90 and the intersection at most 505.

If an observed set lies within 44 vertices of an eligible union, no inequivalent colouring lies within the same radius. Otherwise the triangle inequality puts the two unions at distance at most 88. Each single insertion or deletion counts as one.

### Verification

S600.from536 in P600.lean starts with two LocalData instances, both size bounds, a shared rim and the distance condition. It proves equality of unions and a matching rim class and block for every first colour. The permutation assembly and bounds 505 and 44 are deductions in the text.

Attainability of distance 90 is left open. The theorem neither guarantees an eligible colouring nor rules out more distant ones.

# 591　A weighted inequality for four column pairs

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Why large differences need extra weight

In the five-colour model of study 587 each mixed row has five integers from zero to four summing to five. Other rows vanish. Put gᵢ=fᵢ−Q. Fix a reference column i. On a row write d=fᵢ−fⱼ, let U indicate a nonzero d and H indicate ±2 modulo five.

> **Set K(d)=3U+2d²−6H. For every reference column the sum over its four pairs satisfies the row inequality below, with equality possible on nonconstant rows.**

    Σⱼ K(fᵢ−fⱼ) ≤ 5 Σⱼ gⱼ² + 10 gᵢ²

At absolute differences zero through four, K is 0, 5, 5, 15 and 35. The two smaller nonzero differences count as a single disagreement. Larger differences also pay for the squared mass unexplained by small differences.

## A linear correction that cancels

On a mixed row fix a=fᵢ and put b=fⱼ, u=a−1 and v=b−1. Set ℓ(0)=−5 and ℓ(2)=5, zero otherwise. Check the following for each ordered pair.

    4K(a−b) ≤ 20v² + 15u² + ℓ(a)(4v+u)

For a=0 the right side simplifies to 20v²−20v+20. In order of b from zero through four this gives 60, 20, 20, 60 and 140.

Sum over j distinct from i. Since those four v sum to −u, the last term cancels. The rest total 20Σgⱼ²+40u². Divide by four. Off the mixed rows both sides vanish.

On (0,1,1,1,2) with reference zero both sides are 20. Choosing a one instead gives equality at ten.

### Verification

P591.lean checks all 25 pairs and the cancellation for arbitrary i without a symmetry assumption.

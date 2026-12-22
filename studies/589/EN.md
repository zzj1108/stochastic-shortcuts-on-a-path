# 589　An exact row formula for two deficient columns

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Freedom after three columns agree

In the pentagon model of study 587 suppose exactly columns j and k have positive deficits. Write a=fⱼ and b=fₖ. The other three have squared distance zero from one another. By volume XIII they coincide in a binary column t. Let Q mark mixed rows and D=δⱼ+δₖ.

> **Let s count disagreements of a and t and let h count rows where a−t is ±2 modulo five. Then s=5D+2h and h≤D. Thus the counts of the two exceptional row types can be recovered.**

Mixed rows obey a+b+3t=5. At t=1 we have (0,2), (1,1) or (2,0). At t=0 both entries are at most four, leaving only two unordered possibilities.

    t=0     {1,4} → (a−t)²+(b−t)² = 17

    t=0     {2,3} → (a−t)²+(b−t)² = 13

## From a row identity to inversion

Let U indicate a≠t and H indicate a−t congruent to ±2. Only the second exceptional type has H=1. The list above, together with zero rows off Q, gives

    (a−t)²+(b−t)² = 2U + 15(Q−t) − 4H .

The left side sums to 25D. Since Σ(Q−t)=D the right gives 25D=2s+15D−4h. Also H≤Q−t, proving both assertions.

### Reading counts from the support

The second exceptional type occurs (s−5D)/2 times and the first occurs (7D−s)/2 times. Exactly s−D rows have t=1 and a≠b. In particular s and D have the same parity.

At D=14 study 581 alone still allows five even values between 90 and 98. The next study excludes all five using sign frequencies.

### Verification

P589.lean proves the row identity, summed formula and cap on h. Inversion is algebraic.

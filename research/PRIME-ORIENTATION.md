# Erdős #820: bounding a whole common-orientation divisor

For any positive exponent n and modulus D, if `2^n ≡ 1 (mod D)` and `3 ≡ 2^r (mod D)`, then
`D < 6^⌊√n⌋`. Among the integer products `2^i 3^j` with both exponents at most `⌊√n⌋`, the
map to `i+rj mod n` has a collision: the input grid is bigger than n. Distinct integer products
in the same class are congruent modulo D. Their positive difference is strictly below the bound.

The lemma applies to a **product** of pairwise coprime moduli having one orientation, via CRT.
It is not a total common gcd bound: even in the genuine prime exponent example n=1931, the common
gcd is 3863·50207, and the slopes modulo the factors are 1758 and 666. Within one prime-length cycle
the residue 2 has exact order n at each nontrivial modulus, so no slope works for the whole gcd.
All of these claims are statements with complete proofs in the companion source.

This is an elementary ceiling and a scoped obstruction, not a novelty-priority claim or a proof
of infinitely many exponents with common gcd one. It complements the existing [lower cutoff](PRIME-EXPONENT-CUTOFF.md) without importing the Dirichlet lane. Positive control: both factors
individually have the displayed orientation. Negative control: no single orientation survives
both. Kernel verification uses ordinary reduction.

```sh
lake env lean -DwarningAsError=true Erdos820/PrimeOrientation.lean
```

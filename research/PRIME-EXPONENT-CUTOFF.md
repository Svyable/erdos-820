# Transporting Jacobsthal gaps to prime-exponent factor gaps

**Scope.** The local all-bases transfer and fixed-cutoff infinitude are Lean-checked.
The growing-cutoff corollary below is a written application of published sieve and
Linnik theorems, not a Lean theorem. Neither result proves that the gcd in Erdős
#820 is 1 infinitely often.

## Exact transport

Let $M\ge1$, $\gcd(m,M)=1$, and suppose that for each $1\le k\le C$ some prime
$r\le R$ divides both $M$ and $m+k$. Take a prime $p>R$ with $pm\equiv1\pmod M$.
For every integer $a\ge1$, a prime $q\mid a^p-1$ with $q\nmid a-1$ has
multiplicative order $p$ for $a$ modulo $q$; hence $q=kp+1$ with $k\ge1$. If
$k\le C$, the associated $r$ divides $p(m+k)\equiv kp+1=q\pmod r$. But
$r\le R<p<q$, impossible. So $q>Cp+1$. This holds in every base simultaneously.
Dirichlet's theorem gives arbitrarily large such $p$ for each fixed covered interval.

The case $m=1,\ M=\prod_{r\le C+1}r$ recovers every fixed $C$, since $k+1>1$
has a prime divisor at most $C+1$. For the 11-primorial $2310$, the nontrivial
anchor $113$ has 13 covered successors and $3557\cdot113\equiv1\pmod{2310}$;
the proof checks $q>46242$. As a negative scope control, the prime $43$ is
$1\bmod 6$, thus excludes multipliers up to 3, yet $431=10\cdot43+1$ divides
both $2^{43}-1$ and $3^{43}-1$.

## Quantitative application (written)

Write $\log_j$ for the $j$-fold iterated natural logarithm.
[Ford–Green–Konyagin–Maynard–Tao, *Long gaps between primes*](https://arxiv.org/abs/1412.5029),
§3, equation (3.1) and the residue-cover conclusion on page 9, gives for every
sufficiently large $z$ (rescaling by their fixed $C$) a block of length
$K\gg z\log z\,\log_3 z/\log_2 z$ covered by one residue class for each prime
at most $z$. This uses the residue cover, not just the existence of a prime gap,
which would not control the prime factors of its interior.

Translate the classes by the Chinese remainder theorem so that the block is
a run of nonunits modulo $P(z)=\prod_{r\le z}r$. Let $m$ be the last coprime
integer before the run (translating the block by a full period if needed).
Its first $K$ successors are all nonunits. Choose a prime $s\in(z,2z)$ by
Bertrand and combine $p\equiv m^{-1}\pmod{P(z)}$ with $p\equiv1\pmod s$.
The resulting class modulo $sP(z)$ is a unit.
[Linnik's theorem](https://arxiv.org/abs/0906.2749) supplies a prime in this
class with $\log p\ll\log(sP(z))\ll z$ by Chebyshev. Its $1\pmod s$ condition
gives $p>s>z$, hence these primes are unbounded.

Apply the exact transport with $R=z,\ C=K$. The function
$F(t)=t\log t\,\log_3 t/\log_2 t$ is eventually increasing and
$F(Dt)\asymp F(t)$ for fixed $D>0$. The inequality $\log p\ll z$ therefore gives
$$q\gg p\log p\,\log_2 p\,\frac{\log_4 p}{\log_3 p}$$
on infinitely many prime exponents $p$, for every prime $q\mid a^p-1$ not dividing
$a-1$, simultaneously in every base $a\ge1$. In particular it bounds the
least common prime witness to badness for #820 if one exists. This is a lower
cutoff on witness size; there is no upper bound supplied for the remaining
witnesses and no coprimality resolution. Naive bounded-multiplier sieving alone
cannot find a witness on these exponents. No priority claim is made.

## Reproduction

    lake exe cache get
    lake env lean -DwarningAsError=true Erdos820/PrimeExponentCutoff.lean

The exact Lean core audits seven public targets at its end. The
Fan–Pollack shifted-prime divisor ceiling and the existing Solution/Challenge
files are not used or changed.

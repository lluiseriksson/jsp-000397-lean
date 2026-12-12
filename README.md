# Erdős problem 491 in Lean 4

[**JSP000397.erdos_491**](JSP000397/Erdos491.lean) proves that a real arithmetic
function additive on positive coprime arguments, with uniformly bounded
consecutive differences, satisfies $f(n) = c\log n + O(1)$ for some real $c$.

The difference bound includes $n=0$. The proof makes no assumption that
$f(0)=0$. The conclusion is an asymptotic estimate along the natural numbers.

## Build and check

Use [elan](https://github.com/leanprover/elan) and Git. The project pins Lean
and Mathlib to v4.34.1. The submodule is required for two counting estimates.

```sh
git clone --recurse-submodules --shallow-submodules https://github.com/lluiseriksson/jsp-000397-lean.git
cd jsp-000397-lean
lake exe cache get
lake --wfail build
cat > /tmp/check491.lean <<'LEAN'
import JSP000397
#check @JSP000397.erdos_491
#print axioms JSP000397.erdos_491
LEAN
lake env lean /tmp/check491.lean
```

For an existing checkout, run `git submodule update --init --depth 1` first.
The expected axiom list is `[propext, Classical.choice, Quot.sound]`.

## How the proof works

1. [Powers](JSP000397/Powers.lean) compares geometric sums for $x$ and $x^r$
   along common multiples of $x-1$ and $x^r-1$. The resulting estimate
   $|f(x^r)-r f(x)| \le (r+1)C$ gives a Cauchy criterion by comparing
   exponents $r$ and $s$ at their product.
2. [Homogeneous](JSP000397/Homogeneous.lean) takes the limit
   $g(x)=\lim_{r\to\infty} f(x^r)/r$. This function stays within $2C$ of
   $f$ for every positive $x$. It is additive on coprime products and linear
   on powers. Factoring out prime powers then gives complete additivity.
3. [WirsingCore](JSP000397/WirsingCore.lean) subtracts the greatest common
   lower slope $c$ of $g(p)$ against $\log p$ on primes. The residual is
   nonnegative. [PrimeScales](JSP000397/PrimeScales.lean) shows that a
   positive residual at one prime would raise the lower slope at every
   prime. The key is to find primes $n,q$ of low and high slope with
   $q\mid nu+1$ for small $u$. Nonnegativity and the difference bound
   would force the high value at $q$ below the low value at $n$ plus a
   controlled error. Hence $g(x)=c\log x$ on positive integers.
4. The resulting sublogarithmic error satisfies the hypotheses of the
   [coprime iteration](JSP000397/WirsingStep1.lean) $a\mapsto a(a+1)$.
   This gives the required bounded remainder in Mathlib's asymptotic notation.

## Sources and credit

- **P. Erdős** proved related cases in 1946 and posed the bounded difference
  problem in *Some unsolved problems* (1961), p. 237. See
  [Erdős Problem 491](https://www.erdosproblems.com/491).
- **E. Wirsing** gave the mathematical solution in *A characterization of
  log n as an additive arithmetic function*, Symposia Mathematica IV
  (1970), pp. 45-57. This development proves the characterization by an
  elementary argument. Its organization follows the steps above.
- **Lluis Eriksson** ([@lluiseriksson](https://github.com/lluiseriksson)),
  Lean 4 formalization in this repository, developed with AI assistance
  under human direction and review.
- The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/ErdosProblems/491.lean)
  is reproduced under [Apache 2.0](LICENSE-Apache-2.0). The theorem uses the
  project namespace and is exported by `import JSP000397`.
- The [earlier formalization in plby/lean-proofs](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos491)
  informed the proof and supplies `Erdos491.positive_prime_density` and
  `Erdos491.not_dense_affine_avoidance`, with their prerequisites. Lake
  compiles these modules directly from the pinned Git submodule. The earlier
  final theorem and rigidity and homogenization modules are outside the
  import chain. The external library alone uses a compatibility setting for
  deprecated Lean 4.33 names. The [MIT license](LICENSE) covers original
  work in this repository and does not relicense third-party sources.

The corresponding catalog record is
[JSP-000397](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0301-0400.md#JSP-000397).

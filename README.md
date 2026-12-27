# Erdős Problem 711 (Part II) — Lean 4 Formalization

This repository contains a complete, sorry-free Lean 4 formalization of **Erdős Problem 711 (Part II)** (`Erdos711.erdos_711.parts.ii`) from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/711.lean):

> For $n, m \in \mathbb{N}$, let $f(n, m)$ be the minimal $L$ such that the open interval $(m, m + L)$ contains $n$ pairwise distinct integers $a_1, \dots, a_n$ with $i \mid a_i$ for all $1 \le i \le n$. Then $\max_m (f(n, m) - f(n, n)) \to \infty$ as $n \to \infty$.

- **Formalized by**: **Gemini Neon**
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **Original Mathematics**: Wouter van Doorn (2026), [*On the length of an interval that contains distinct multiples of the first $n$ positive integers*](https://arxiv.org/abs/2601.16972), *Integers* 26 (2026), #A7; Paul Erdős & Carl Pomerance (1980), *Matching the natural numbers up to $n$ with distinct multiples in another interval*, *Indag. Math.* 83 (2), 147–161.
- **Upstream Statement**: `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/711.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Proof Overview

The proof in `Solution.lean` is completely self-contained on top of Mathlib (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and follows van Doorn's transfer method combined with elementary diagonal bounds:

1. **van Doorn's Transfer Inequality**: For all $k \ge 1$ and $n$,
   $$kn + f(kn, kn) \le k^2 n + f(n, k^2 n).$$
2. **Diagonal Lower Bound** ($f(N, N) \ge \frac{1}{10} N (\log N)^{3/10}$ for all sufficiently large $N$):
   Applying the Erdős–Pomerance smooth-number obstruction on the geometric progression $m_t = K^t$ with smoothness bound $y = K^3$ forces Fibonacci-type growth $D_t \ge D_{t-1} + D_{t-2}$ for $D_t = \Psi(K^{t+1}, K^3) - \Psi(K^t, K^3)$, contradicting the elementary prime-factorization upper bound on $\Psi(K^{2s+1}, K^3)$. The Erdős–Pomerance scaling lemma transfers this to all sufficiently large $N$.
3. **Diagonal Upper Bound** ($f(n, n) \le 300 n \sqrt{\log n}$ for all sufficiently large $n$):
   Splitting $\{1, \dots, n\}$ at $n / M$ with $M \approx 2\sqrt{\log n}$, large indices $i > n / M$ are matched explicitly into $(n, M n]$ via $a_i = \lfloor n / i \rfloor (\lfloor n / i \rfloor + 1) i$, while small indices $i \le n / M$ are matched into $(M n, (101 M + 1) n)$ using Hall's Marriage Theorem on prime multiples, Mathlib's `Chebyshev` prime-counting bounds, and the elementary bound $\omega(j) \le 5 \log j / \log \log j$.
4. **Conclusion**: Setting $k = \lfloor (\log n)^{3/10} / 20 \rfloor$ yields $f(n, k^2 n) - f(n, n) \ge \frac{1}{1000} n (\log n)^{3/5} - 300 n \sqrt{\log n} \to \infty$.

## Verification

```bash
lake build Challenge Solution
```

- `Solution.lean`: **0 errors, 0 warnings, 0 sorry**
- Axioms of `Erdos711.erdos_711.parts.ii`: strictly `[propext, Classical.choice, Quot.sound]`
- `set_option pp.all true` statement & shared-definition parity between `Challenge` and `Solution`: **0 diff**

## License

Apache-2.0 (see `LICENSE`).

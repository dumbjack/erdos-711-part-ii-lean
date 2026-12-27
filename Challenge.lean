/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

/-!
# Erdős Problem 711 (Part II) — Challenge Statement

Upstream source: `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/711.lean`,
commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

*References:*
- [erdosproblems.com/711](https://www.erdosproblems.com/711)
- [ErPo80] Erdős, P. and Pomerance, C.,
  *Matching the natural numbers up to $n$ with distinct multiples in another interval* (1980).
- [Er92c] Erdős, P., *Some of my forgotten problems in number theory*.
  Hardy-Ramanujan J. (1992), 34–50.
- [vD26] van Doorn, W.,
  [*On the length of an interval that contains distinct multiples of the first $n$ positive
  integers*](https://arxiv.org/abs/2601.16972). Integers 26 (2026), #A7.
-/

@[expose] public section

namespace Erdos711

open Filter

/-- There are distinct $a_1,\ldots,a_n$ in the open interval $(m,m+L)$ such that
$i \mid a_i$ for every $1 \leq i \leq n$. -/
def HasDivisibleDistinctTuple (n m L : ℕ) : Prop :=
  ∃ a : Fin n → ℕ,
    Function.Injective a ∧
      ∀ i : Fin n, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i

/-- $L$ is the minimal interval length for the parameters $(n,m)$. -/
def IsMinimalIntervalLength (n m L : ℕ) : Prop :=
  HasDivisibleDistinctTuple n m L ∧
    ∀ L', HasDivisibleDistinctTuple n m L' → L ≤ L'

/-- Prove that $\max_m (f(n,m)-f(n,n)) \to \infty$.

This was proved by van Doorn [vD26], who obtained the stronger lower bound
$f(n,m)-f(n,n) \gg n\log n/\log\log n$ for a suitable $m=m(n)$ and all large $n$. -/
theorem erdos_711.parts.ii : ∀ B : ℕ, ∀ᶠ n in atTop,
    ∃ m Lm Ln : ℕ, IsMinimalIntervalLength n m Lm ∧
      IsMinimalIntervalLength n n Ln ∧ B ≤ Lm - Ln := by
  sorry

end Erdos711

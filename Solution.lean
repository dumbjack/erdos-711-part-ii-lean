/-
Copyright 2026 Hong Haomiao (dumbjack), formalized by Gemini Neon.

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
# Erdős Problem 711 (Part II) — Formalized Proof

Formalizes `Erdos711.erdos_711.parts.ii` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/711.lean`,
commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`), proving that
$\max_m (f(n,m) - f(n,n)) \to \infty$ as $n \to \infty$.

Formalization completed by Gemini Neon; maintained by Hong Haomiao (`@dumbjack`).

## Proof Outline
1. **Existence & Transfer (van Doorn 2026, Lemma 2)**:
   For all $k, n \ge 1$, $k n + f(k n, k n) \le k^2 n + f(n, k^2 n)$.
2. **Diagonal Lower Bound ($f(N, N) \ge c N (\log N)^{3/10}$)**:
   Using the Erdős–Pomerance smooth-number obstruction on the geometric progression
   $m_t = K^t$ with smoothness bound $y = K^3$, assuming $f(m_t, m_t) \le (K-1) m_t$
   forces Fibonacci-type growth $D_t \ge D_{t-1} + D_{t-2}$ for
   $D_t = \Psi(K^{t+1}, K^3) - \Psi(K^t, K^3)$, contradicting the elementary
   factorization upper bound $\Psi(K^{2s+1}, K^3) \le (L_N + 2)^{K^3}$.
   The Erdős–Pomerance scaling lemma transfers this to all large $N$.
3. **Diagonal Upper Bound ($f(n, n) \le 300 n \sqrt{\log n}$)**:
   Split $\{1, \dots, n\}$ at $n / M$ with $M \approx 2\sqrt{\log n}$.
   - For $i \in (n/M, n]$, the explicit map $a_i = \lfloor n/i \rfloor (\lfloor n/i \rfloor + 1) i$
     injects into $(n, M n]$.
   - For $i \in [1, n/M]$, Hall's Marriage Theorem on prime multiples $j = p i \in (M n, (101 M + 1) n)$
     succeeds because $\pi(101 y) - \pi(y) \ge 19 y / \log y$ (from Mathlib's `Chebyshev` bounds)
     exceeds the maximum distinct-prime-factor count $\omega(j) \le 5 \log j / \log \log j$.
4. **Conclusion**:
   Choosing $k \approx \frac{1}{12} (\log n)^{3/10}$ in van Doorn's transfer inequality yields
   $f(n, k^2 n) - f(n, n) \ge c n (\log n)^{3/5} - 300 n \sqrt{\log n} \to \infty$.

*References:*
- [erdosproblems.com/711](https://www.erdosproblems.com/711)
- [ErPo80] Erdős, P. and Pomerance, C.,
  *Matching the natural numbers up to $n$ with distinct multiples in another interval*,
  Indag. Math. 83 (2) (1980), 147–161.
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

/-! ### Step 0: Existence of minimal interval length -/

private lemma exists_hasDivisibleDistinctTuple (n m : ℕ) :
    ∃ L : ℕ, HasDivisibleDistinctTuple n m L := by
  refine ⟨n * n + 1, fun i => ((m + i.val * n) / (i.val + 1) + 1) * (i.val + 1), ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    have hi_lo : m + i.val * n < ((m + i.val * n) / (i.val + 1) + 1) * (i.val + 1) := by
      have := Nat.lt_div_mul_add (a := m + i.val * n) (b := i.val + 1) (Nat.succ_pos i.val)
      linarith
    have hi_hi : ((m + i.val * n) / (i.val + 1) + 1) * (i.val + 1) ≤ m + (i.val + 1) * n := by
      have h1 : (m + i.val * n) / (i.val + 1) * (i.val + 1) ≤ m + i.val * n :=
        Nat.div_mul_le_self _ _
      have h2 : i.val + 1 ≤ n := i.isLt
      nlinarith
    have hj_lo : m + j.val * n < ((m + j.val * n) / (j.val + 1) + 1) * (j.val + 1) := by
      have := Nat.lt_div_mul_add (a := m + j.val * n) (b := j.val + 1) (Nat.succ_pos j.val)
      linarith
    have hj_hi : ((m + j.val * n) / (j.val + 1) + 1) * (j.val + 1) ≤ m + (j.val + 1) * n := by
      have h1 : (m + j.val * n) / (j.val + 1) * (j.val + 1) ≤ m + j.val * n :=
        Nat.div_mul_le_self _ _
      have h2 : j.val + 1 ≤ n := j.isLt
      nlinarith
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (i.val + 1) * n ≤ j.val * n := Nat.mul_le_mul_right n hlt
      omega
    · have : (j.val + 1) * n ≤ i.val * n := Nat.mul_le_mul_right n hgt
      omega
  · intro i
    dsimp only
    have hi_lo : m + i.val * n < ((m + i.val * n) / (i.val + 1) + 1) * (i.val + 1) := by
      have := Nat.lt_div_mul_add (a := m + i.val * n) (b := i.val + 1) (Nat.succ_pos i.val)
      linarith
    have hi_hi : ((m + i.val * n) / (i.val + 1) + 1) * (i.val + 1) ≤ m + (i.val + 1) * n := by
      have h1 : (m + i.val * n) / (i.val + 1) * (i.val + 1) ≤ m + i.val * n :=
        Nat.div_mul_le_self _ _
      have h2 : i.val + 1 ≤ n := i.isLt
      nlinarith
    have hmul : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
    exact ⟨by omega, by omega, dvd_mul_left _ _⟩

open Classical in
private noncomputable def minLen (n m : ℕ) : ℕ :=
  Nat.find (exists_hasDivisibleDistinctTuple n m)

open Classical in
private lemma isMinimalIntervalLength_minLen (n m : ℕ) :
    IsMinimalIntervalLength n m (minLen n m) :=
  ⟨Nat.find_spec (exists_hasDivisibleDistinctTuple n m),
   fun _L' hL' => Nat.find_min' (exists_hasDivisibleDistinctTuple n m) hL'⟩

private lemma hasDivisibleDistinctTuple_mono {n m L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (h1 : HasDivisibleDistinctTuple n m L₁) : HasDivisibleDistinctTuple n m L₂ := by
  obtain ⟨a, ha_inj, ha_prop⟩ := h1
  exact ⟨a, ha_inj, fun i => ⟨(ha_prop i).1, lt_of_lt_of_le (ha_prop i).2.1 (by omega), (ha_prop i).2.2⟩⟩

/-! ### Step 1: van Doorn's Transfer Inequality -/

private lemma van_doorn_transfer {k n : ℕ} (hk : 1 ≤ k) :
    k * n + minLen (k * n) (k * n) ≤ k ^ 2 * n + minLen n (k ^ 2 * n) := by
  set L := minLen n (k ^ 2 * n)
  obtain ⟨a, ha_inj, ha_prop⟩ := (isMinimalIntervalLength_minLen n (k ^ 2 * n)).1
  have hkn_le : k * n ≤ k ^ 2 * n := by
    have : k ≤ k ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right n this
  have htuple : HasDivisibleDistinctTuple (k * n) (k * n) (k ^ 2 * n - k * n + L) := by
    refine ⟨fun j => if h : j.val < n then a ⟨j.val, h⟩ else k * (j.val + 1), ?_, ?_⟩
    · intro j₁ j₂ heq
      dsimp only at heq
      by_cases h₁ : j₁.val < n <;> by_cases h₂ : j₂.val < n
      · simp only [dite_eq_left h₁, dite_eq_left h₂] at heq
        have := ha_inj heq
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · simp only [dite_eq_left h₁, dite_eq_right h₂] at heq
        have hgt : k ^ 2 * n < a ⟨j₁.val, h₁⟩ := (ha_prop ⟨j₁.val, h₁⟩).1
        have hle : k * (j₂.val + 1) ≤ k ^ 2 * n := by
          have : j₂.val + 1 ≤ k * n := j₂.isLt
          calc k * (j₂.val + 1) ≤ k * (k * n) := Nat.mul_le_mul_left k this
            _ = k ^ 2 * n := by ring
        omega
      · simp only [dite_eq_right h₁, dite_eq_left h₂] at heq
        have hgt : k ^ 2 * n < a ⟨j₂.val, h₂⟩ := (ha_prop ⟨j₂.val, h₂⟩).1
        have hle : k * (j₁.val + 1) ≤ k ^ 2 * n := by
          have : j₁.val + 1 ≤ k * n := j₁.isLt
          calc k * (j₁.val + 1) ≤ k * (k * n) := Nat.mul_le_mul_left k this
            _ = k ^ 2 * n := by ring
        omega
      · simp only [dite_eq_right h₁, dite_eq_right h₂] at heq
        have : j₁.val + 1 = j₂.val + 1 := Nat.eq_of_mul_eq_mul_left (by omega) heq
        exact Fin.ext (by omega)
    · intro j
      dsimp only
      by_cases h : j.val < n
      · simp only [dite_eq_left h]
        obtain ⟨h1, h2, h3⟩ := ha_prop ⟨j.val, h⟩
        exact ⟨by omega, by omega, h3⟩
      · simp only [dite_eq_right h]
        have hlo : k * n < k * (j.val + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have hhi : k * (j.val + 1) ≤ k ^ 2 * n := by
          have : j.val + 1 ≤ k * n := j.isLt
          calc k * (j.val + 1) ≤ k * (k * n) := Nat.mul_le_mul_left k this
            _ = k ^ 2 * n := by ring
        have hLpos : 1 ≤ L := by
          by_cases hn : n = 0
          · have hlt := j.isLt
            simp [hn] at hlt
          · have h0 := ha_prop ⟨0, Nat.pos_of_ne_zero hn⟩
            omega
        exact ⟨hlo, by omega, dvd_mul_left (j.val + 1) k⟩
  have hmin := (isMinimalIntervalLength_minLen (k * n) (k * n)).2 _ htuple
  omega

/-! ### Step 2: Erdős–Pomerance Scaling Lemma -/

private lemma scaling_lower_bound {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (n / m) * (minLen m m - 1) ≤ m + minLen n n := by
  set q := n / m
  have hq : 1 ≤ q := Nat.div_pos hmn hm
  set L := minLen n n
  obtain ⟨a, ha_inj, ha_prop⟩ := (isMinimalIntervalLength_minLen n n).1
  have htuple : HasDivisibleDistinctTuple m m ((m + L) / q + 1) := by
    refine ⟨fun j => a ⟨q * (j.val + 1) - 1, ?_⟩ / q, ?_, ?_⟩
    · have h1 : q * (j.val + 1) ≤ q * m := Nat.mul_le_mul_left q j.isLt
      have h2 : q * m ≤ n := Nat.div_mul_le_self n m
      have h3 : 1 ≤ q * (j.val + 1) := Nat.mul_pos hq (Nat.succ_pos _)
      omega
    · intro j₁ j₂ heq
      dsimp only at heq
      have h1 : q * (j₁.val + 1) ≤ n :=
        le_trans (Nat.mul_le_mul_left q j₁.isLt) (Nat.div_mul_le_self n m)
      have h2 : q * (j₂.val + 1) ≤ n :=
        le_trans (Nat.mul_le_mul_left q j₂.isLt) (Nat.div_mul_le_self n m)
      have hp1 : 1 ≤ q * (j₁.val + 1) := Nat.mul_pos hq (Nat.succ_pos _)
      have hp2 : 1 ≤ q * (j₂.val + 1) := Nat.mul_pos hq (Nat.succ_pos _)
      have hd1 : q ∣ a ⟨q * (j₁.val + 1) - 1, by omega⟩ := by
        have h := (ha_prop ⟨q * (j₁.val + 1) - 1, by omega⟩).2.2
        have hsub : q * (j₁.val + 1) - 1 + 1 = q * (j₁.val + 1) := by omega
        rw [hsub] at h
        exact dvd_trans (dvd_mul_right q _) h
      have hd2 : q ∣ a ⟨q * (j₂.val + 1) - 1, by omega⟩ := by
        have h := (ha_prop ⟨q * (j₂.val + 1) - 1, by omega⟩).2.2
        have hsub : q * (j₂.val + 1) - 1 + 1 = q * (j₂.val + 1) := by omega
        rw [hsub] at h
        exact dvd_trans (dvd_mul_right q _) h
      have ha_eq : a ⟨q * (j₁.val + 1) - 1, by omega⟩ = a ⟨q * (j₂.val + 1) - 1, by omega⟩ := by
        have e1 := Nat.mul_div_cancel' hd1
        have e2 := Nat.mul_div_cancel' hd2
        rw [← e1, ← e2, heq]
      have hidx := congrArg Fin.val (ha_inj ha_eq)
      simp only at hidx
      have hmul_eq : q * (j₁.val + 1) = q * (j₂.val + 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left hq hmul_eq
      exact Fin.ext (by omega)
    · intro j
      dsimp only
      have h1 : q * (j.val + 1) ≤ n :=
        le_trans (Nat.mul_le_mul_left q j.isLt) (Nat.div_mul_le_self n m)
      have hp1 : 1 ≤ q * (j.val + 1) := Nat.mul_pos hq (Nat.succ_pos _)
      obtain ⟨hlo, hhi, hdvd⟩ := ha_prop ⟨q * (j.val + 1) - 1, by omega⟩
      have hsub : q * (j.val + 1) - 1 + 1 = q * (j.val + 1) := by omega
      rw [hsub] at hdvd
      have hdq : q ∣ a ⟨q * (j.val + 1) - 1, by omega⟩ := dvd_trans (dvd_mul_right q _) hdvd
      have hmul_eq : q * (a ⟨q * (j.val + 1) - 1, by omega⟩ / q) = a ⟨q * (j.val + 1) - 1, by omega⟩ :=
        Nat.mul_div_cancel' hdq
      refine ⟨?_, ?_, ?_⟩
      · have hqm : q * m ≤ n := Nat.div_mul_le_self n m
        by_contra hle
        push Not at hle
        have : q * (a ⟨q * (j.val + 1) - 1, by omega⟩ / q) ≤ q * m := Nat.mul_le_mul_left q hle
        omega
      · have hn_lt : n < q * m + m := by
          have := Nat.lt_div_mul_add (a := n) (b := m) hm
          change n < q * m + m at this
          exact this
        have hlt_q : q * (a ⟨q * (j.val + 1) - 1, by omega⟩ / q) < q * m + (m + L) := by omega
        have hdiv_lt : (m + L) < q * ((m + L) / q + 1) := by
          have := Nat.lt_div_mul_add (a := m + L) (b := q) hq
          linarith
        by_contra hge
        push Not at hge
        have : q * (m + ((m + L) / q + 1)) ≤ q * (a ⟨q * (j.val + 1) - 1, by omega⟩ / q) :=
          Nat.mul_le_mul_left q hge
        linarith
      · obtain ⟨c, hc⟩ := hdvd
        refine ⟨c, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hq
        rw [hmul_eq, hc]
        ring
  have hmin : minLen m m ≤ (m + L) / q + 1 := (isMinimalIntervalLength_minLen m m).2 _ htuple
  have h1 : minLen m m - 1 ≤ (m + L) / q := Nat.sub_le_of_le_add hmin
  calc q * (minLen m m - 1) ≤ q * ((m + L) / q) := Nat.mul_le_mul_left q h1
    _ ≤ m + L := Nat.mul_div_le (m + L) q

/-! ### Step 3: Smooth-Number Obstruction & Diagonal Lower Bound -/

open Classical in
private noncomputable def smoothFinset (a b y : ℕ) : Finset ℕ :=
  (Finset.Ioc a b).filter (fun m => ∀ p, p.Prime → p ∣ m → p ≤ y)

private lemma smooth_mul {y a b : ℕ}
    (ha : ∀ p, p.Prime → p ∣ a → p ≤ y)
    (hb : ∀ p, p.Prime → p ∣ b → p ≤ y) :
    ∀ p, p.Prime → p ∣ a * b → p ≤ y := by
  intro p hp hdiv
  rcases hp.dvd_mul.mp hdiv with h1 | h2
  · exact ha p hp h1
  · exact hb p hp h2

private lemma smooth_obstruction {K t : ℕ} (hK : 2 ≤ K) (ht : 2 ≤ t)
    (hL : minLen (K ^ t) (K ^ t) ≤ (K - 1) * K ^ t) :
    (smoothFinset (K ^ (t - 2)) (K ^ t) (K ^ 3)).card ≤
      (smoothFinset (K ^ t) (K ^ (t + 1)) (K ^ 3)).card := by
  have htuple : HasDivisibleDistinctTuple (K ^ t) (K ^ t) ((K - 1) * K ^ t) :=
    hasDivisibleDistinctTuple_mono hL (isMinimalIntervalLength_minLen (K ^ t) (K ^ t)).1
  obtain ⟨a, ha_inj, ha_prop⟩ := htuple
  have hKt_pos : 0 < K ^ t := pow_pos (by omega) t
  have hsum : K ^ t + (K - 1) * K ^ t = K ^ (t + 1) := by
    have h1 : 1 + (K - 1) = K := by omega
    calc K ^ t + (K - 1) * K ^ t = (1 + (K - 1)) * K ^ t := by ring
      _ = K * K ^ t := by rw [h1]
      _ = K ^ (t + 1) := by rw [pow_succ']
  let f : ℕ → ℕ := fun i => if h : 1 ≤ i ∧ i ≤ K ^ t then a ⟨i - 1, by omega⟩ else 0
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    simp only [Finset.mem_coe, smoothFinset, Finset.mem_filter, Finset.mem_Ioc] at hi ⊢
    obtain ⟨⟨hilo, hihi⟩, hismooth⟩ := hi
    have hipos : 1 ≤ i := by
      have : 0 < K ^ (t - 2) := pow_pos (by omega) _
      omega
    have hf : f i = a ⟨i - 1, by omega⟩ := dite_eq_left ⟨hipos, hihi⟩
    rw [hf]
    obtain ⟨h1, h2, h3⟩ := ha_prop ⟨i - 1, by omega⟩
    have hsub : i - 1 + 1 = i := by omega
    rw [hsub] at h3
    obtain ⟨q, hq⟩ := h3
    have hq_lt : q < K ^ 3 := by
      have hpow : K ^ (t - 2) * K ^ 3 = K ^ (t + 1) := by
        rw [← pow_add]
        congr 1
        omega
      by_contra hge
      push Not at hge
      have hmul : K ^ (t - 2) * K ^ 3 < i * q :=
        calc K ^ (t - 2) * K ^ 3 < i * K ^ 3 := Nat.mul_lt_mul_of_pos_right hilo (by positivity)
          _ ≤ i * q := Nat.mul_le_mul_left i hge
      omega
    have hqsmooth : ∀ p, p.Prime → p ∣ q → p ≤ K ^ 3 := by
      intro p hp hdvd
      have hqpos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        omega
      exact le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd hqpos hdvd) hq_lt)
    refine ⟨⟨h1, by omega⟩, ?_⟩
    rw [hq]
    exact smooth_mul hismooth hqsmooth
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_coe, smoothFinset, Finset.mem_filter, Finset.mem_Ioc] at hi₁ hi₂
    have hp1 : 1 ≤ i₁ := by
      have : 0 < K ^ (t - 2) := pow_pos (by omega) _
      omega
    have hp2 : 1 ≤ i₂ := by
      have : 0 < K ^ (t - 2) := pow_pos (by omega) _
      omega
    have hf1 : f i₁ = a ⟨i₁ - 1, by omega⟩ := dite_eq_left ⟨hp1, hi₁.1.2⟩
    have hf2 : f i₂ = a ⟨i₂ - 1, by omega⟩ := dite_eq_left ⟨hp2, hi₂.1.2⟩
    rw [hf1, hf2] at heq
    have hidx := congrArg Fin.val (ha_inj heq)
    simp only at hidx
    omega

private lemma smooth_card_split {a b c y : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (smoothFinset a b y).card + (smoothFinset b c y).card = (smoothFinset a c y).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [smoothFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩) <;> exact ⟨⟨by omega, by omega⟩, hs⟩
    · rintro ⟨⟨h1, h2⟩, hs⟩
      by_cases h : x ≤ b
      · left; exact ⟨⟨h1, h⟩, hs⟩
      · right; exact ⟨⟨by omega, h2⟩, hs⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [smoothFinset, Finset.mem_filter, Finset.mem_Ioc] at hx1 hx2
    omega

private lemma smooth_card_upper (X y : ℕ) :
    (smoothFinset 0 X y).card ≤ (Nat.log 2 X + 2) ^ y := by
  let P : Finset ℕ := (Finset.Icc 1 y).filter Nat.Prime
  have hP_card : P.card ≤ y := by
    calc P.card ≤ (Finset.Icc 1 y).card := Finset.card_filter_le _ _
      _ = y := by simp
  let B := Nat.log 2 X + 2
  let g : ℕ → (P → Fin B) := fun m p =>
    ⟨min (m.factorization p.val) (B - 1), by omega⟩
  have hinj : Set.InjOn g (smoothFinset 0 X y) := by
    intro m₁ hm₁ m₂ hm₂ hEq
    simp only [Finset.mem_coe, smoothFinset, Finset.mem_filter, Finset.mem_Ioc] at hm₁ hm₂
    have hm1_ne : m₁ ≠ 0 := by omega
    have hm2_ne : m₂ ≠ 0 := by omega
    apply Nat.eq_of_factorization_eq hm1_ne hm2_ne
    intro p
    by_cases hp : p.Prime
    · by_cases hpy : p ≤ y
      · have hpP : p ∈ P := by
          simp only [P, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp.one_le, hpy⟩, hp⟩
        have hval := congrArg (fun f => (f ⟨p, hpP⟩).val) hEq
        simp only [g] at hval
        have hlt1 : m₁.factorization p ≤ B - 1 := by
          have hpow : 2 ^ (m₁.factorization p) ≤ m₁ := by
            calc 2 ^ (m₁.factorization p) ≤ p ^ (m₁.factorization p) :=
                  Nat.pow_le_pow_left hp.two_le _
              _ ≤ m₁ := Nat.ordProj_le p hm1_ne
          have hlog : m₁.factorization p ≤ Nat.log 2 X := by
            exact Nat.le_log_of_pow_le (by omega) (le_trans hpow hm₁.1.2)
          omega
        have hlt2 : m₂.factorization p ≤ B - 1 := by
          have hpow : 2 ^ (m₂.factorization p) ≤ m₂ := by
            calc 2 ^ (m₂.factorization p) ≤ p ^ (m₂.factorization p) :=
                  Nat.pow_le_pow_left hp.two_le _
              _ ≤ m₂ := Nat.ordProj_le p hm2_ne
          have hlog : m₂.factorization p ≤ Nat.log 2 X := by
            exact Nat.le_log_of_pow_le (by omega) (le_trans hpow hm₂.1.2)
          omega
        rw [min_eq_left hlt1, min_eq_left hlt2] at hval
        exact hval
      · have h1 : m₁.factorization p = 0 := by
          by_contra hne
          have hdvd : p ∣ m₁ := Nat.dvd_of_factorization_pos hne
          exact hpy (hm₁.2 p hp hdvd)
        have h2 : m₂.factorization p = 0 := by
          by_contra hne
          have hdvd : p ∣ m₂ := Nat.dvd_of_factorization_pos hne
          exact hpy (hm₂.2 p hp hdvd)
        rw [h1, h2]
    · rw [Nat.factorization_eq_zero_of_not_prime m₁ hp,
          Nat.factorization_eq_zero_of_not_prime m₂ hp]
  calc (smoothFinset 0 X y).card
      ≤ Fintype.card (P → Fin B) := by
        simpa using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    _ = B ^ P.card := by simp
    _ ≤ B ^ y := Nat.pow_le_pow_right (by omega) hP_card

private lemma exists_large_minLen_on_geom {K s : ℕ} (hK : 2 ≤ K)
    (hs : K ^ 3 * (Nat.log 2 ((2 * s + 1) * (Nat.log 2 K + 1) + 2) + 1) < s) :
    ∃ t, 2 ≤ t ∧ t ≤ 2 * s ∧ (K - 1) * K ^ t < minLen (K ^ t) (K ^ t) := by
  by_contra hall
  push Not at hall
  let D : ℕ → ℕ := fun t => (smoothFinset (K ^ t) (K ^ (t + 1)) (K ^ 3)).card
  have hD0 : 1 ≤ D 0 := by
    have hmem : K ∈ smoothFinset (K ^ 0) (K ^ 1) (K ^ 3) := by
      simp only [smoothFinset, Finset.mem_filter, Finset.mem_Ioc, pow_zero, pow_one]
      refine ⟨⟨by omega, le_rfl⟩, fun p _ hdvd => ?_⟩
      have : p ≤ K := Nat.le_of_dvd (by omega) hdvd
      have : K ≤ K ^ 3 := le_self_pow₀ (by omega) (by omega)
      omega
    exact Finset.card_pos.mpr ⟨K, hmem⟩
  have hD0_le_D1 : D 0 ≤ D 1 := by
    have hD0_eq : D 0 = K - 1 := by
      have : smoothFinset 1 K (K ^ 3) = Finset.Ioc 1 K := by
        ext x
        simp only [smoothFinset, Finset.mem_filter, Finset.mem_Ioc, and_iff_left_iff_imp]
        intro ⟨hx1, hxk⟩ p _ hdvd
        have : p ≤ x := Nat.le_of_dvd (by omega) hdvd
        have : K ≤ K ^ 3 := le_self_pow₀ (by omega) (by omega)
        omega
      simp [D, this]
    have hD1_eq : D 1 = K ^ 2 - K := by
      have : smoothFinset K (K ^ 2) (K ^ 3) = Finset.Ioc K (K ^ 2) := by
        ext x
        simp only [smoothFinset, Finset.mem_filter, Finset.mem_Ioc, and_iff_left_iff_imp]
        intro ⟨hx1, hxk⟩ p _ hdvd
        have : p ≤ x := Nat.le_of_dvd (by omega) hdvd
        have : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [D, this]
    rw [hD0_eq, hD1_eq]
    have hK2 : 2 * K ≤ K ^ 2 + 1 := by nlinarith
    omega
  have hrec : ∀ t, 2 ≤ t → t ≤ 2 * s → D (t - 2) + D (t - 1) ≤ D t := by
    intro t ht1 ht2
    have hobs := smooth_obstruction hK ht1 (hall t ht1 ht2)
    have hpow1 : K ^ (t - 2) ≤ K ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : K ^ (t - 1) ≤ K ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    have hsplit := smooth_card_split (y := K ^ 3) hpow1 hpow2
    have hsub1 : t - 2 + 1 = t - 1 := by omega
    have hsub2 : t - 1 + 1 = t := by omega
    simp only [D, hsub1, hsub2]
    omega
  -- We only need 2 ^ s ≤ D (2 * s)
  have h2s_le : 2 ^ s ≤ D (2 * s) := by
    have haux : ∀ j, j ≤ s → 2 ^ j ≤ D (2 * j) := by
      intro j
      induction j with
      | zero => intro _; exact hD0
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 : D (2 * j) ≤ D (2 * j + 1) := by
          cases j with
          | zero => exact hD0_le_D1
          | succ j' =>
            have hrec' := hrec (2 * j' + 3) (by omega) (by omega)
            have hs1 : 2 * j' + 3 - 2 = 2 * j' + 1 := by omega
            have hs2 : 2 * j' + 3 - 1 = 2 * (j' + 1) := by omega
            have hs3 : 2 * j' + 3 = 2 * (j' + 1) + 1 := by omega
            rw [hs1, hs2, hs3] at hrec'
            omega
        have hrec1 := hrec (2 * j + 2) (by omega) (by omega)
        have hs1 : 2 * j + 2 - 2 = 2 * j := by omega
        have hs2 : 2 * j + 2 - 1 = 2 * j + 1 := by omega
        have hs3 : 2 * j + 2 = 2 * (j + 1) := by omega
        rw [hs1, hs2, hs3] at hrec1
        rw [pow_succ']
        omega
    exact haux s le_rfl
  have hD_le : D (2 * s) ≤ (smoothFinset 0 (K ^ (2 * s + 1)) (K ^ 3)).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [smoothFinset, Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
    exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩
  have hup := smooth_card_upper (K ^ (2 * s + 1)) (K ^ 3)
  have hlogK : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by omega) K
  have hpow_lt : K ^ (2 * s + 1) < 2 ^ ((2 * s + 1) * (Nat.log 2 K + 1)) := by
    calc K ^ (2 * s + 1) < (2 ^ (Nat.log 2 K + 1)) ^ (2 * s + 1) :=
          Nat.pow_lt_pow_left hlogK (by omega)
      _ = 2 ^ ((2 * s + 1) * (Nat.log 2 K + 1)) := by rw [← pow_mul, mul_comm]
  have hlog_le : Nat.log 2 (K ^ (2 * s + 1)) ≤ (2 * s + 1) * (Nat.log 2 K + 1) := by
    have : Nat.log 2 (K ^ (2 * s + 1)) ≤ Nat.log 2 (2 ^ ((2 * s + 1) * (Nat.log 2 K + 1))) :=
      Nat.log_mono_right (le_of_lt hpow_lt)
    simpa [Nat.log_pow (by omega : 1 < 2)] using this
  set M := (2 * s + 1) * (Nat.log 2 K + 1) + 2
  have h2s_le_M : 2 ^ s ≤ M ^ (K ^ 3) := by
    calc 2 ^ s ≤ D (2 * s) := h2s_le
      _ ≤ (smoothFinset 0 (K ^ (2 * s + 1)) (K ^ 3)).card := hD_le
      _ ≤ (Nat.log 2 (K ^ (2 * s + 1)) + 2) ^ (K ^ 3) := hup
      _ ≤ M ^ (K ^ 3) := Nat.pow_le_pow_left (by omega) _
  have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by omega) M
  have hcontra : 2 ^ s < 2 ^ (K ^ 3 * (Nat.log 2 M + 1)) := by
    calc 2 ^ s ≤ M ^ (K ^ 3) := h2s_le_M
      _ < (2 ^ (Nat.log 2 M + 1)) ^ (K ^ 3) := Nat.pow_lt_pow_left hM_lt (by positivity)
      _ = 2 ^ (K ^ 3 * (Nat.log 2 M + 1)) := by rw [← pow_mul, mul_comm]
  have hlt_exp : s < K ^ 3 * (Nat.log 2 M + 1) :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hcontra
  omega

private lemma rpow_small_eventually :
    ∀ᶠ x : ℝ in atTop,
      (x ^ ((9 : ℝ) / 10) + 1) * (Real.log (2 * x + 4) / Real.log 2 + 2) *
        (Real.log (x ^ ((3 : ℝ) / 10) + 1) / Real.log 2 + 2) < x / (8 * Real.log 2) := by
    have h1 : (fun x : ℝ => Real.log (2 * x + 4)) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 40)) := by
      have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)
      have hcomp := hlog.comp_tendsto (show Tendsto (fun x : ℝ => 2 * x + 4) atTop atTop by
        exact Tendsto.atTop_add (tendsto_id.const_mul_atTop (by norm_num)) tendsto_const_nhds)
      have hbig : (fun x : ℝ => (2 * x + 4) ^ ((1 : ℝ) / 40)) =O[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 40)) := by
        refine Asymptotics.IsBigO.of_bound ((3 : ℝ) ^ ((1 : ℝ) / 40)) ?_
        filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      exact hcomp.trans_isBigO hbig
    have h2 : (fun x : ℝ => Real.log (x ^ ((3 : ℝ) / 10) + 1)) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 40)) := by
      have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)
      refine (Asymptotics.IsBigO.trans_isLittleO ?_ hlog)
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg (by
            have : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 10) := Real.one_le_rpow (by linarith) (by norm_num)
            linarith)),
          Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
      apply Real.log_le_log (by positivity)
      have : x ^ ((3 : ℝ) / 10) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at this
      have : x ^ ((3 : ℝ) / 10) + 1 ≤ 2 * x := by linarith
      -- Actually x^(3/10) + 1 ≤ x for x ≥ 4!
      have h310 : x ^ ((3 : ℝ) / 10) ≤ x ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hsqrt : x ^ ((1 : ℝ) / 2) ≤ x / 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]
        nlinarith
      linarith
    have h1' : ∀ᶠ x : ℝ in atTop, Real.log (2 * x + 4) / Real.log 2 + 2 ≤ x ^ ((1 : ℝ) / 40) := by
      have hb := h1.bound (show (0 : ℝ) < Real.log 2 / 2 by positivity)
      have hge : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ x ^ ((1 : ℝ) / 40) :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).eventually_ge_atTop 4
      filter_upwards [hb, hge, eventually_ge_atTop (4 : ℝ)] with x hx hx4 hxge
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
          Real.norm_of_nonneg (by positivity)] at hx
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdiv : Real.log (2 * x + 4) / Real.log 2 ≤ x ^ ((1 : ℝ) / 40) / 2 := by
        rw [div_le_iff₀ hlog2]
        linarith
      linarith
    have h2' : ∀ᶠ x : ℝ in atTop, Real.log (x ^ ((3 : ℝ) / 10) + 1) / Real.log 2 + 2 ≤ x ^ ((1 : ℝ) / 40) := by
      have hb := h2.bound (show (0 : ℝ) < Real.log 2 / 2 by positivity)
      have hge : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ x ^ ((1 : ℝ) / 40) :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).eventually_ge_atTop 4
      filter_upwards [hb, hge, eventually_ge_atTop (4 : ℝ)] with x hx hx4 hxge
      have hx310 : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 10) := Real.one_le_rpow (by linarith) (by norm_num)
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
          Real.norm_of_nonneg (by positivity)] at hx
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdiv : Real.log (x ^ ((3 : ℝ) / 10) + 1) / Real.log 2 ≤ x ^ ((1 : ℝ) / 40) / 2 := by
        rw [div_le_iff₀ hlog2]
        linarith
      linarith
    have hpow : ∀ᶠ x : ℝ in atTop, (16 * Real.log 2) * (2 * x ^ ((19 : ℝ) / 20)) < x := by
      have hge : ∀ᶠ x : ℝ in atTop, 32 * Real.log 2 < x ^ ((1 : ℝ) / 20) :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).eventually_gt_atTop (32 * Real.log 2)
      filter_upwards [hge, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hmul : x ^ ((19 : ℝ) / 20) * x ^ ((1 : ℝ) / 20) = x := by
        rw [← Real.rpow_add (by linarith)]
        norm_num
      have hpos : 0 < x ^ ((19 : ℝ) / 20) := by positivity
      nlinarith
    filter_upwards [h1', h2', hpow, eventually_ge_atTop (4 : ℝ)] with x hx1 hx2 hxpow hxge
    have h910 : (1 : ℝ) ≤ x ^ ((9 : ℝ) / 10) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha : 0 ≤ Real.log (2 * x + 4) / Real.log 2 + 2 := by
      have : 0 ≤ Real.log (2 * x + 4) := Real.log_nonneg (by linarith)
      positivity
    have hb : 0 ≤ Real.log (x ^ ((3 : ℝ) / 10) + 1) / Real.log 2 + 2 := by
      have : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 10) := Real.one_le_rpow (by linarith) (by norm_num)
      have : 0 ≤ Real.log (x ^ ((3 : ℝ) / 10) + 1) := Real.log_nonneg (by linarith)
      positivity
    have hprod : (x ^ ((9 : ℝ) / 10) + 1) * (Real.log (2 * x + 4) / Real.log 2 + 2) *
        (Real.log (x ^ ((3 : ℝ) / 10) + 1) / Real.log 2 + 2) ≤
        (2 * x ^ ((9 : ℝ) / 10)) * x ^ ((1 : ℝ) / 40) * x ^ ((1 : ℝ) / 40) := by
      gcongr
      linarith
    have hcomb : (2 * x ^ ((9 : ℝ) / 10)) * x ^ ((1 : ℝ) / 40) * x ^ ((1 : ℝ) / 40) =
        2 * x ^ ((19 : ℝ) / 20) := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      norm_num
    rw [lt_div_iff₀ (by positivity)]
    nlinarith

private lemma diagonal_lower_bound :
    ∀ᶠ N : ℕ in atTop, ((N : ℝ) * (Real.log (N : ℝ)) ^ ((3 : ℝ) / 10)) / 10 ≤ (minLen N N : ℝ) := by
  have h_tendsto : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h_tendsto.eventually rpow_small_eventually,
      h_tendsto.eventually (eventually_ge_atTop (1000 : ℝ)),
      eventually_ge_atTop 10000] with N hsmall hlogN hN
  set x : ℝ := Real.log (N : ℝ)
  set K : ℕ := ⌊x ^ ((3 : ℝ) / 10)⌋₊
  have hx_ge : 1000 ≤ x := hlogN
  have hK_ge : 7 ≤ K := by
    apply Nat.le_floor
    have h1 : (7 : ℝ) ^ (10 : ℕ) ≤ (1000 : ℝ) ^ (3 : ℕ) := by norm_num
    have h2 : (7 : ℝ) ^ (10 : ℕ) ≤ x ^ (3 : ℕ) :=
      le_trans h1 (pow_le_pow_left₀ (by norm_num) hx_ge 3)
    have h3 : ((7 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) ≤ (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    rw [← Real.rpow_natCast (7 : ℝ) 10, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast x 3, ← Real.rpow_mul (by positivity)] at h3
    norm_num at h3
    exact h3
  have hK_le : (K : ℝ) ≤ x ^ ((3 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hK_gt : x ^ ((3 : ℝ) / 10) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  set L_N : ℕ := Nat.log 2 N
  have hLN_ge : x / Real.log 2 - 1 < (L_N : ℝ) := by
    have hlt : N < 2 ^ (L_N + 1) := Nat.lt_pow_succ_log_self (by omega) N
    have hltR : (N : ℝ) < (2 : ℝ) ^ (L_N + 1) := by exact_mod_cast hlt
    have hlog := Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog2]
    linarith
  have hLN_le : (L_N : ℝ) ≤ x / Real.log 2 := by
    have hle : 2 ^ L_N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hleR : (2 : ℝ) ^ L_N ≤ (N : ℝ) := by exact_mod_cast hle
    have hlog := Real.log_le_log (by positivity) hleR
    rw [Real.log_pow] at hlog
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2]
    exact hlog
  set d := Nat.log 2 K + 1
  set s := L_N / (4 * d)
  have hd_le : (d : ℝ) ≤ Real.log (x ^ ((3 : ℝ) / 10) + 1) / Real.log 2 + 2 := by
    have hle : 2 ^ (Nat.log 2 K) ≤ K := Nat.pow_log_le_self 2 (by omega)
    have hleR : (2 : ℝ) ^ (Nat.log 2 K) ≤ (K : ℝ) := by exact_mod_cast hle
    have hlog := Real.log_le_log (by positivity) hleR
    rw [Real.log_pow] at hlog
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (Nat.log 2 K : ℝ) ≤ Real.log (K : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
    have h2 : Real.log (K : ℝ) ≤ Real.log (x ^ ((3 : ℝ) / 10) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have h3 : Real.log (K : ℝ) / Real.log 2 ≤ Real.log (x ^ ((3 : ℝ) / 10) + 1) / Real.log 2 :=
      div_le_div_of_nonneg_right h2 hlog2.le
    push_cast [d]
    linarith
  have hM_le : ((2 * s + 1) * d + 2 : ℝ) ≤ 2 * x + 4 := by
    have h2sd : 2 * s * d ≤ L_N := by
      calc 2 * s * d ≤ s * (4 * d) := by nlinarith
        _ ≤ L_N := Nat.div_mul_le_self L_N (4 * d)
    have h2sdR : (2 * s * d : ℝ) ≤ (L_N : ℝ) := by exact_mod_cast h2sd
    have hd_lt : (d : ℝ) ≤ x / 4 := by
      have hK_lt_x : (K : ℝ) ≤ x := by
        have : x ^ ((3 : ℝ) / 10) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [Real.rpow_one] at this
        linarith
      have hlogK : (Nat.log 2 K : ℝ) ≤ Real.log (K : ℝ) / Real.log 2 := by
        have hle : (2 : ℝ) ^ (Nat.log 2 K) ≤ (K : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at hlog
        exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
      have hlogx : Real.log x ≤ x / 10 := by
        have := Real.log_le_sub_one_of_pos (show 0 < x / 20 by linarith)
        have hlog20 : Real.log 20 < 4 := by
          have : (20 : ℝ) < Real.exp 4 := by
            have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by
              have := Real.exp_one_gt_d9
              linarith
            have h2 : (2.7 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 4
            rw [← Real.exp_nat_mul] at h2
            norm_num at h2
            linarith
          exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
        rw [Real.log_div (by linarith) (by norm_num)] at this
        linarith
      have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : Real.log (K : ℝ) / Real.log 2 ≤ Real.log x / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hK_lt_x) (by positivity)
      have h2 : Real.log x / Real.log 2 ≤ (x / 10) / 0.69 := by
        calc Real.log x / Real.log 2 ≤ (x / 10) / Real.log 2 := by gcongr
          _ ≤ (x / 10) / 0.69 := by gcongr
      have h3 : (x / 10) / 0.69 = (10 / 69) * x := by ring
      push_cast [d]
      linarith
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hLN_bound : (L_N : ℝ) ≤ 1.5 * x := by
      have hdiv69 : x / 0.69 = (100 / 69) * x := by ring
      calc (L_N : ℝ) ≤ x / Real.log 2 := hLN_le
        _ ≤ x / 0.69 := by gcongr
        _ ≤ 1.5 * x := by linarith
    linarith
  have hs_cond : K ^ 3 * (Nat.log 2 ((2 * s + 1) * d + 2) + 1) < s := by
    suffices hR : ((K ^ 3 * (Nat.log 2 ((2 * s + 1) * d + 2) + 1) : ℕ) : ℝ) < (s : ℝ) by
      exact_mod_cast hR
    have hlogM : (Nat.log 2 ((2 * s + 1) * d + 2) + 1 : ℝ) ≤ Real.log (2 * x + 4) / Real.log 2 + 2 := by
      have hle : (2 : ℝ) ^ (Nat.log 2 ((2 * s + 1) * d + 2)) ≤ ((2 * s + 1) * d + 2 : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at hlog
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : (Nat.log 2 ((2 * s + 1) * d + 2) : ℝ) ≤
          Real.log ((2 * s + 1) * d + 2 : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
      have h2 : Real.log ((2 * s + 1) * d + 2 : ℝ) ≤ Real.log (2 * x + 4) :=
        Real.log_le_log (by positivity) hM_le
      have h3 : Real.log ((2 * s + 1) * d + 2 : ℝ) / Real.log 2 ≤ Real.log (2 * x + 4) / Real.log 2 :=
        div_le_div_of_nonneg_right h2 hlog2.le
      linarith
    have hK3_le : ((K ^ 3 : ℕ) : ℝ) ≤ x ^ ((9 : ℝ) / 10) := by
      push_cast
      calc (K : ℝ) ^ (3 : ℕ) ≤ (x ^ ((3 : ℝ) / 10)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hK_le 3
        _ = x ^ ((9 : ℝ) / 10) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
          norm_num
    have hs_ge : (L_N : ℝ) / (4 * (d : ℝ)) - 1 < (s : ℝ) := by
      have hdiv : L_N < (s + 1) * (4 * d) := by
        have hlt := Nat.lt_div_mul_add (a := L_N) (b := 4 * d) (by positivity)
        change L_N < s * (4 * d) + 4 * d at hlt
        nlinarith
      have hdivR : (L_N : ℝ) < ((s : ℝ) + 1) * (4 * (d : ℝ)) := by exact_mod_cast hdiv
      have hd_pos : (0 : ℝ) < 4 * (d : ℝ) := by positivity
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
      linarith
    push_cast
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2x4 : 0 ≤ Real.log (2 * x + 4) := Real.log_nonneg (by linarith)
    have hprod_plus : ((K : ℝ) ^ 3 * ((Nat.log 2 ((2 * s + 1) * d + 2) : ℝ) + 1) + 1) * (d : ℝ) <
        x / (8 * Real.log 2) := by
      have hK3_add : (K : ℝ) ^ 3 * ((Nat.log 2 ((2 * s + 1) * d + 2) : ℝ) + 1) + 1 ≤
          (x ^ ((9 : ℝ) / 10) + 1) * (Real.log (2 * x + 4) / Real.log 2 + 2) := by
        have ha : (K : ℝ) ^ 3 ≤ x ^ ((9 : ℝ) / 10) := by exact_mod_cast hK3_le
        have hb : (Nat.log 2 ((2 * s + 1) * d + 2) : ℝ) + 1 ≤ Real.log (2 * x + 4) / Real.log 2 + 2 := by
          exact_mod_cast hlogM
        nlinarith [show (0 : ℝ) ≤ x ^ ((9 : ℝ) / 10) by positivity,
                   show (0 : ℝ) ≤ (K : ℝ) ^ 3 by positivity,
                   show (0 : ℝ) ≤ Real.log (2 * x + 4) / Real.log 2 by positivity]
      calc ((K : ℝ) ^ 3 * ((Nat.log 2 ((2 * s + 1) * d + 2) : ℝ) + 1) + 1) * (d : ℝ)
          ≤ (x ^ ((9 : ℝ) / 10) + 1) * (Real.log (2 * x + 4) / Real.log 2 + 2) *
              (Real.log (x ^ ((3 : ℝ) / 10) + 1) / Real.log 2 + 2) := by
            have hnn : 0 ≤ (x ^ ((9 : ℝ) / 10) + 1) * (Real.log (2 * x + 4) / Real.log 2 + 2) := by positivity
            gcongr
        _ < x / (8 * Real.log 2) := hsmall
    have hLN_ge2 : x / (2 * Real.log 2) ≤ (L_N : ℝ) := by
      have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have h1 : 1 ≤ x / (2 * Real.log 2) := by rw [le_div_iff₀ (by positivity)]; linarith
      have h2 : x / Real.log 2 - x / (2 * Real.log 2) = x / (2 * Real.log 2) := by ring
      linarith
    have hdiv_ge : x / (8 * Real.log 2 * (d : ℝ)) ≤ (L_N : ℝ) / (4 * (d : ℝ)) := by
      have : x / (2 * Real.log 2) / (4 * (d : ℝ)) = x / (8 * Real.log 2 * (d : ℝ)) := by
        field_simp; ring
      rw [← this]
      exact div_le_div_of_nonneg_right hLN_ge2 (by positivity)
    have hlt_div : (K : ℝ) ^ 3 * ((Nat.log 2 ((2 * s + 1) * d + 2) : ℝ) + 1) + 1 <
        x / (8 * Real.log 2 * (d : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.log 2)).mp hprod_plus
      linarith
    linarith
  obtain ⟨t, ht2, ht2s, hmin_gt⟩ := exists_large_minLen_on_geom (by omega : 2 ≤ K) hs_cond
  set m := K ^ t
  have hm_pos : 1 ≤ m := Nat.one_le_pow t K (by omega)
  have hm_le_sqrt : m * m ≤ N := by
    have hK_lt : K < 2 ^ d := Nat.lt_pow_succ_log_self (by omega) K
    have hm_le : m ≤ 2 ^ (2 * s * d) := by
      calc m = K ^ t := rfl
        _ ≤ K ^ (2 * s) := Nat.pow_le_pow_right (by omega) ht2s
        _ ≤ (2 ^ d) ^ (2 * s) := Nat.pow_le_pow_left (le_of_lt hK_lt) _
        _ = 2 ^ (2 * s * d) := by rw [← pow_mul, mul_comm]
    have h4sd : 4 * s * d ≤ L_N := by
      calc 4 * s * d = s * (4 * d) := by ring
        _ ≤ L_N := Nat.div_mul_le_self L_N (4 * d)
    calc m * m ≤ 2 ^ (2 * s * d) * 2 ^ (2 * s * d) := Nat.mul_le_mul hm_le hm_le
      _ = 2 ^ (4 * s * d) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ L_N := Nat.pow_le_pow_right (by omega) h4sd
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hm_le_N : m ≤ N := le_trans (Nat.le_mul_self m) hm_le_sqrt
  have hscale := scaling_lower_bound hm_pos hm_le_N
  -- Now q = N / m ≥ N / (2 * m) since m ≤ N / m (from m*m ≤ N)
  have hm_le_q : m ≤ N / m := (Nat.le_div_iff_mul_le hm_pos).mpr hm_le_sqrt
  have hq_ge : (N : ℝ) / (2 * (m : ℝ)) ≤ ((N / m : ℕ) : ℝ) := by
    have hdiv : N < (N / m + 1) * m := by
      have := Nat.lt_div_mul_add (a := N) (b := m) hm_pos
      linarith
    have hdivR : (N : ℝ) < ((N / m : ℕ) + 1) * (m : ℝ) := by exact_mod_cast hdiv
    have h2 : (N / m : ℕ) + 1 ≤ 2 * (N / m) := by omega
    have h2R : ((N / m : ℕ) : ℝ) + 1 ≤ 2 * ((N / m : ℕ) : ℝ) := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < (m : ℝ) by positivity]
  have hm_le_sqrtR : (m : ℝ) ≤ (N : ℝ) / 100 := by
    have h1 : (m : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le_sqrt
    have hN100 : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    by_cases hm100 : (m : ℝ) ≤ 100
    · linarith
    · push Not at hm100
      have : 100 * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hm100.le (by positivity)
      linarith
  have hscaleR : ((N / m : ℕ) : ℝ) * ((minLen m m - 1 : ℕ) : ℝ) ≤ (m : ℝ) + (minLen N N : ℝ) := by
    exact_mod_cast hscale
  have hmin_ge : ((K - 1 : ℕ) : ℝ) * (m : ℝ) ≤ ((minLen m m - 1 : ℕ) : ℝ) := by
    have : (K - 1) * m ≤ minLen m m - 1 := Nat.le_sub_one_of_lt hmin_gt
    exact_mod_cast this
  have hK_minus : (K : ℝ) - 1 = ((K - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 7) hK_ge)]; simp
  have hK_lower : x ^ ((3 : ℝ) / 10) / 2 ≤ ((K - 1 : ℕ) : ℝ) := by
    rw [← hK_minus]
    have h7 : (7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
    linarith
  have hLHS : ((N : ℝ) * x ^ ((3 : ℝ) / 10)) / 4 ≤ ((N / m : ℕ) : ℝ) * ((minLen m m - 1 : ℕ) : ℝ) := by
    calc ((N : ℝ) * x ^ ((3 : ℝ) / 10)) / 4
        = ((N : ℝ) / (2 * (m : ℝ))) * (x ^ ((3 : ℝ) / 10) / 2 * (m : ℝ)) := by
          field_simp; ring
      _ ≤ ((N / m : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          gcongr
      _ ≤ ((N / m : ℕ) : ℝ) * ((minLen m m - 1 : ℕ) : ℝ) := by
          gcongr
  have hx310_ge : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 10) := Real.one_le_rpow (by linarith) (by norm_num)
  have hN_le : (N : ℝ) ≤ (N : ℝ) * x ^ ((3 : ℝ) / 10) := le_mul_of_one_le_right (by positivity) hx310_ge
  linarith

/-! ### Step 4: Diagonal Upper Bound ($f(n, n) \le 300 n \sqrt{\log n}$) -/

private lemma omega_le_five_log_div_log_log :
    ∀ᶠ j : ℕ in atTop,
      (j.primeFactors.card : ℝ) ≤ 5 * Real.log (j : ℝ) / Real.log (Real.log (j : ℝ)) := by
  have hlog : Tendsto (fun j : ℕ => Real.log (j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (100 : ℝ)), eventually_ge_atTop 100] with j hlj hj
  set r := j.primeFactors.card
  set L := Real.log (j : ℝ)
  have hL_ge : 100 ≤ L := hlj
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  by_contra hgt
  push Not at hgt
  -- First, r! ≤ ∏ p ∈ j.primeFactors, p ≤ j
  have hfact_le : r.factorial ≤ j := by
    have hprod_le : ∏ p ∈ j.primeFactors, p ≤ j :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd j)
    have hfact_prod : r.factorial ≤ ∏ p ∈ j.primeFactors, p := by
      -- Any Finset S of positive naturals has (S.card)! ≤ ∏ x ∈ S, x
      have hgen : ∀ (S : Finset ℕ), (∀ x ∈ S, 1 ≤ x) → S.card.factorial ≤ ∏ x ∈ S, x := by
        intro S
        induction S using Finset.strongInduction with
        | H S ih =>
          intro hpos
          by_cases hne : S.Nonempty
          · obtain ⟨m, hmS, hmax⟩ := S.exists_max_image id hne
            have hm_ge : S.card ≤ m := by
              have hsub : S ⊆ Finset.Icc 1 m := fun x hx =>
                Finset.mem_Icc.mpr ⟨hpos x hx, hmax x hx⟩
              calc S.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
                _ = m := by simp
            have hss : S.erase m ⊂ S := Finset.erase_ssubset hmS
            have hih := ih (S.erase m) hss (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
            have hcard : (S.erase m).card + 1 = S.card := Finset.card_erase_add_one hmS
            calc S.card.factorial = ((S.erase m).card + 1).factorial := by rw [hcard]
              _ = S.card * (S.erase m).card.factorial := by rw [Nat.factorial_succ, hcard]
              _ ≤ m * ∏ x ∈ S.erase m, x := Nat.mul_le_mul hm_ge hih
              _ = ∏ x ∈ S, x := Finset.mul_prod_erase S id hmS
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
            simp
      exact hgen j.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le)
    exact le_trans hfact_prod hprod_le
  -- Also (r / 2) ^ (r / 2) ≤ r!
  have hpow_le_fact : (r / 2) ^ (r / 2) ≤ r.factorial := by
    have haux : ∀ a b : ℕ, a ^ b ≤ (a + b).factorial := by
      intro a b
      induction b with
      | zero => exact Nat.factorial_pos a
      | succ b ih =>
        rw [pow_succ', ← Nat.add_assoc, Nat.factorial_succ]
        exact Nat.mul_le_mul (by omega) ih
    have hle : (r / 2 + r / 2).factorial ≤ r.factorial := Nat.factorial_le (by omega)
    exact le_trans (haux (r / 2) (r / 2)) hle
  have hpow_le_j : ((r / 2 : ℕ) : ℝ) ^ (r / 2 : ℕ) ≤ (j : ℝ) := by
    exact_mod_cast le_trans hpow_le_fact hfact_le
  have hr_ge : 4 ≤ r := by
    have hlogL_le : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos (show 0 < L by linarith)]
    have : (5 : ℝ) ≤ 5 * L / Real.log L := by
      rw [le_div_iff₀ hlogL_pos]
      linarith
    have : (5 : ℝ) < (r : ℝ) := lt_of_le_of_lt this hgt
    have : 5 < r := by exact_mod_cast this
    omega
  have hr2_pos : (0 : ℝ) < ((r / 2 : ℕ) : ℝ) := by
    have : 2 ≤ r / 2 := by omega
    positivity
  have hlog_pow := Real.log_le_log (by positivity) hpow_le_j
  rw [Real.log_pow] at hlog_pow
  -- Show (r / 2) ≥ √L so log(r / 2) ≥ (1/2) log L, giving (r/2)*log(r/2) > L
  have hsqrt_le : Real.sqrt L ≤ ((r / 2 : ℕ) : ℝ) := by
    have h1 : (r : ℝ) / 2 - 1 ≤ ((r / 2 : ℕ) : ℝ) := by
      have : r ≤ 2 * (r / 2) + 1 := by omega
      have : (r : ℝ) ≤ 2 * ((r / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hlogL_le_sqrt : Real.log L ≤ 2 * Real.sqrt L := by
      have := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt L by positivity)
      rw [Real.log_sqrt (by linarith)] at this
      linarith
    have h2 : 5 * Real.sqrt L / 2 ≤ 5 * L / Real.log L := by
      rw [div_le_div_iff₀ (by norm_num) hlogL_pos]
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
      nlinarith
    have hsqrt_ge : 10 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    linarith
  have hlog_r2 : Real.log L / 2 ≤ Real.log ((r / 2 : ℕ) : ℝ) := by
    rw [← Real.log_sqrt (by linarith)]
    exact Real.log_le_log (by positivity) hsqrt_le
  have hprod : L < ((r / 2 : ℕ) : ℝ) * Real.log ((r / 2 : ℕ) : ℝ) := by
    have hge1 : 2 * L / Real.log L < ((r / 2 : ℕ) : ℝ) := by
      have h1 : (r : ℝ) / 2 - 1 ≤ ((r / 2 : ℕ) : ℝ) := by
        have : r ≤ 2 * (r / 2) + 1 := by omega
        have : (r : ℝ) ≤ 2 * ((r / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hlogL_le : Real.log L ≤ L / 10 := by
        have := Real.log_le_sub_one_of_pos (show 0 < L / 20 by linarith)
        have hlog20 : Real.log 20 < 4 := by
          have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : (2.7 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 4
          rw [← Real.exp_nat_mul] at h2
          norm_num at h2
          exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at this
        linarith
      have hsplit : 5 * L / Real.log L / 2 = 2 * L / Real.log L + L / (2 * Real.log L) := by ring
      have : (2 : ℝ) ≤ L / (2 * Real.log L) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    calc L = (2 * L / Real.log L) * (Real.log L / 2) := by field_simp
      _ < ((r / 2 : ℕ) : ℝ) * (Real.log L / 2) := by gcongr
      _ ≤ ((r / 2 : ℕ) : ℝ) * Real.log ((r / 2 : ℕ) : ℝ) := by gcongr
  linarith

private lemma primes_in_interval_lower {y : ℕ} (hy : 101 ≤ y) :
    19 * (y : ℝ) / Real.log (y : ℝ) ≤ (((Finset.Ioc y (101 * y)).filter Nat.Prime).card : ℝ) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  -- Identify card of primes in (y, 101*y] with π(101*y) - π(y)
  have hcard_eq : ((Finset.Ioc y (101 * y)).filter Nat.Prime).card =
      Nat.primeCounting (101 * y) - Nat.primeCounting y := by
    have hcount : ∀ m : ℕ, Nat.primeCounting m = ((Finset.Icc 1 m).filter Nat.Prime).card := by
      intro m
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · intro ⟨hp1, hp2⟩; exact ⟨⟨hp2.one_le, by omega⟩, hp2⟩
      · intro ⟨⟨_, hp1⟩, hp2⟩; exact ⟨by omega, hp2⟩
    rw [hcount (101 * y), hcount y]
    have hdisj : Disjoint ((Finset.Icc 1 y).filter Nat.Prime) ((Finset.Ioc y (101 * y)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
      omega
    have hunion : (Finset.Icc 1 y).filter Nat.Prime ∪ (Finset.Ioc y (101 * y)).filter Nat.Prime =
        (Finset.Icc 1 (101 * y)).filter Nat.Prime := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h : x ≤ y
        · left; exact ⟨⟨h1, h⟩, hp⟩
        · right; exact ⟨⟨by omega, h2⟩, hp⟩
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hsum
    omega
  have hmono : Nat.primeCounting y ≤ Nat.primeCounting (101 * y) :=
    Nat.monotone_primeCounting (by omega)
  rw [hcard_eq, Nat.cast_sub hmono]
  -- Lower bound on π(101*y) from Chebyshev.pi_ge_of_four_le
  have hlow : 25 * (y : ℝ) / Real.log (y : ℝ) ≤ (Nat.primeCounting (101 * y) : ℝ) := by
    have hcheb := Chebyshev.pi_ge_of_four_le (n := 101 * y) (by omega)
    have hlog101 : Real.log ((101 * y : ℕ) : ℝ) ≤ 2 * Real.log (y : ℝ) := by
      have hle : ((101 * y : ℕ) : ℝ) ≤ (y : ℝ) ^ (2 : ℕ) := by
        push_cast
        have hyR : (101 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
        nlinarith
      calc Real.log ((101 * y : ℕ) : ℝ) ≤ Real.log ((y : ℝ) ^ (2 : ℕ)) :=
            Real.log_le_log (by positivity) hle
        _ = 2 * Real.log (y : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h101 : 25 * (y : ℝ) / Real.log (y : ℝ) ≤
        ((101 * y : ℕ) : ℝ) * Real.log 2 / Real.log ((101 * y : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hlogy_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < 101 * y)))]
      push_cast at hlog101 ⊢
      calc 25 * (y : ℝ) * Real.log (101 * (y : ℝ))
          ≤ 25 * (y : ℝ) * (2 * Real.log (y : ℝ)) := by gcongr
        _ = 50 * (y : ℝ) * Real.log (y : ℝ) := by ring
        _ ≤ 101 * (y : ℝ) * Real.log 2 * Real.log (y : ℝ) := by
          have : 50 * (y : ℝ) ≤ 101 * (y : ℝ) * Real.log 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right this hlogy_pos.le
    exact le_trans h101 hcheb
  -- Upper bound on π(y) from Chebyshev.pi_le_log4_mul_div
  have hhigh : (Nat.primeCounting y : ℝ) ≤ 6 * (y : ℝ) / Real.log (y : ℝ) := by
    have hcheb := Chebyshev.pi_le_log4_mul_div (x := (y : ℝ)) (by exact_mod_cast (by omega : 1 < y))
    rw [Nat.floor_natCast] at hcheb
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlogsqrt : Real.log (Real.sqrt (y : ℝ)) = Real.log (y : ℝ) / 2 :=
      Real.log_sqrt hy_pos.le
    rw [hlog4, hlogsqrt] at hcheb
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hterm1 : 2 * Real.log 2 * (y : ℝ) / (Real.log (y : ℝ) / 2) ≤ 4 * (y : ℝ) / Real.log (y : ℝ) := by
      have : 2 * Real.log 2 * (y : ℝ) / (Real.log (y : ℝ) / 2) = 4 * Real.log 2 * (y : ℝ) / Real.log (y : ℝ) := by
        field_simp; ring
      rw [this]
      gcongr
      linarith
    have hterm2 : Real.sqrt (y : ℝ) ≤ 2 * (y : ℝ) / Real.log (y : ℝ) := by
      rw [le_div_iff₀ hlogy_pos]
      have hlog_le : Real.log (Real.sqrt (y : ℝ)) ≤ Real.sqrt (y : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (y : ℝ) by positivity)]
      rw [Real.log_sqrt hy_pos.le] at hlog_le
      have hsq : Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) = (y : ℝ) := Real.mul_self_sqrt hy_pos.le
      nlinarith [show 0 ≤ Real.sqrt (y : ℝ) by positivity]
    have hsum6 : 4 * (y : ℝ) / Real.log (y : ℝ) + 2 * (y : ℝ) / Real.log (y : ℝ) =
        6 * (y : ℝ) / Real.log (y : ℝ) := by ring
    linarith
  have hsub19 : 25 * (y : ℝ) / Real.log (y : ℝ) - 6 * (y : ℝ) / Real.log (y : ℝ) =
      19 * (y : ℝ) / Real.log (y : ℝ) := by ring
  linarith

private lemma div_log_mono {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have hf : MonotoneOn (fun t : ℝ => t / Real.log t) (Set.Ici (Real.exp 1)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
      have hlog_ne : Real.log t ≠ 0 := ne_of_gt (lt_of_lt_of_le (by rw [Real.log_exp]; norm_num) (Real.log_le_log (Real.exp_pos 1) ht))
      exact (continuousAt_id.div (Real.continuousAt_log ht_pos.ne') hlog_ne).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) ht
      have hlog_ne : Real.log t ≠ 0 := ne_of_gt (lt_trans (by rw [Real.log_exp]; norm_num) (Real.log_lt_log (Real.exp_pos 1) ht))
      exact (differentiableAt_id.div (Real.differentiableAt_log ht_pos.ne') hlog_ne).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) ht
      have hlog_gt : 1 < Real.log t := by
        have := Real.log_lt_log (Real.exp_pos 1) ht
        rwa [Real.log_exp] at this
      have hderiv : HasDerivAt (fun x : ℝ => x / Real.log x)
          ((1 * Real.log t - t * t⁻¹) / (Real.log t) ^ 2) t :=
        (hasDerivAt_id t).div (Real.hasDerivAt_log ht_pos.ne') (by linarith)
      rw [hderiv.deriv, mul_inv_cancel₀ ht_pos.ne', one_mul]
      exact div_nonneg (by linarith) (sq_nonneg _)
  exact hf ha (le_trans ha hab) hab

private lemma diagonal_upper_bound :
    ∀ᶠ n : ℕ in atTop, (minLen n n : ℝ) ≤ 300 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp omega_le_five_log_div_log_log
  filter_upwards [hlog.eventually (eventually_ge_atTop (1000 : ℝ)),
      eventually_ge_atTop (max J₀ 10000)] with n hlogn hn
  set M : ℕ := ⌊2 * Real.sqrt (Real.log (n : ℝ))⌋₊ + 1
  have hM_ge : 2 * Real.sqrt (Real.log (n : ℝ)) < (M : ℝ) := by
    push_cast [M]
    exact Nat.lt_floor_add_one _
  have hM_le : (M : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) + 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.sqrt (Real.log (n : ℝ)) by positivity)
    push_cast [M]
    linarith
  have hM_ge11 : 11 ≤ M := by
    have : (60 : ℝ) < (M : ℝ) := by
      have : (30 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        linarith
      linarith
    have : 60 < M := by exact_mod_cast this
    omega
  -- Show HasDivisibleDistinctTuple n n (101 * M * n)
  have htuple : HasDivisibleDistinctTuple n n (101 * M * n) := by
    -- Piece 1: Hall matching for S1 = {i ∈ Fin n | i.val + 1 ≤ n / M} into (M*n, (101*M + 1)*n)
    let S1 : Finset (Fin n) := Finset.univ.filter (fun i => i.val + 1 ≤ n / M)
    let nbr : Fin n → Finset ℕ := fun i =>
      let y := M * n / (i.val + 1)
      ((Finset.Ioc y (101 * y)).filter Nat.Prime).image (fun p => p * (i.val + 1))
    have hHall : ∀ U ⊆ S1, U.card ≤ (U.biUnion nbr).card := by
      intro U hUS1
      -- Double counting: each i ∈ U has |nbr i| ≥ 19 * M^2 / log(M^2),
      -- each j ∈ U.biUnion nbr has ≤ ω(j) neighbors in U.
      set D : ℝ := 19 * ((M : ℝ) ^ 2) / Real.log ((M : ℝ) ^ 2)
      have hD_pos : 0 < D := by
        have hM2_gt : (1 : ℝ) < (M : ℝ) ^ 2 := by
          have : (11 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge11
          nlinarith
        exact div_pos (by positivity) (Real.log_pos hM2_gt)
      -- Lower bound on |nbr i| for i ∈ U
      have hdeg_left : ∀ i ∈ U, D ≤ ((nbr i).card : ℝ) := by
        intro i hiU
        have hiS1 := hUS1 hiU
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hiS1
        set y := M * n / (i.val + 1)
        have hy_ge_M2 : M ^ 2 ≤ y := by
          rw [Nat.le_div_iff_mul_le (Nat.succ_pos i.val)]
          have h1 : (i.val + 1) * M ≤ n := by
            calc (i.val + 1) * M ≤ (n / M) * M := Nat.mul_le_mul_right M hiS1
              _ ≤ n := Nat.div_mul_le_self n M
          calc M ^ 2 * (i.val + 1) = M * ((i.val + 1) * M) := by ring
            _ ≤ M * n := Nat.mul_le_mul_left M h1
        have hy_ge101 : 101 ≤ y := by
          have : 101 ≤ M ^ 2 := by nlinarith
          omega
        have hinj_mul : Set.InjOn (fun p => p * (i.val + 1)) ((Finset.Ioc y (101 * y)).filter Nat.Prime) := by
          intro p₁ _ p₂ _ heq
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos i.val) heq
        have hcard : (nbr i).card = ((Finset.Ioc y (101 * y)).filter Nat.Prime).card :=
          Finset.card_image_of_injOn hinj_mul
        rw [hcard]
        have hprim := primes_in_interval_lower hy_ge101
        have hM2_ge_e : Real.exp 1 ≤ (M : ℝ) ^ 2 := by
          have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have h2 : (11 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge11
          nlinarith
        have hmono := div_log_mono hM2_ge_e (show (M : ℝ) ^ 2 ≤ (y : ℝ) by exact_mod_cast hy_ge_M2)
        have : 19 * ((M : ℝ) ^ 2 / Real.log ((M : ℝ) ^ 2)) ≤ 19 * ((y : ℝ) / Real.log (y : ℝ)) := by
          gcongr
        linarith [show 19 * ((M : ℝ) ^ 2) / Real.log ((M : ℝ) ^ 2) = 19 * ((M : ℝ) ^ 2 / Real.log ((M : ℝ) ^ 2)) by ring,
                  show 19 * (y : ℝ) / Real.log (y : ℝ) = 19 * ((y : ℝ) / Real.log (y : ℝ)) by ring]
      -- Upper bound on degree of j ∈ U.biUnion nbr
      have hdeg_right : ∀ j ∈ U.biUnion nbr, ((U.filter (fun i => j ∈ nbr i)).card : ℝ) ≤ D := by
        intro j hj
        obtain ⟨i₀, hi₀U, hj_in⟩ := Finset.mem_biUnion.mp hj
        simp only [nbr, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hj_in
        obtain ⟨p₀, ⟨⟨hp₀_lo, hp₀_hi⟩, hp₀_pr⟩, hp₀_eq⟩ := hj_in
        have hj_gt : M * n < j := by
          rw [← hp₀_eq]
          have := Nat.lt_div_mul_add (a := M * n) (b := i₀.val + 1) (Nat.succ_pos i₀.val)
          have h1 : M * n / (i₀.val + 1) + 1 ≤ p₀ := hp₀_lo
          have h2 : (M * n / (i₀.val + 1) + 1) * (i₀.val + 1) ≤ p₀ * (i₀.val + 1) :=
            Nat.mul_le_mul_right _ h1
          linarith
        have hj_le : j ≤ 101 * M * n := by
          rw [← hp₀_eq]
          have h1 : M * n / (i₀.val + 1) * (i₀.val + 1) ≤ M * n := Nat.div_mul_le_self _ _
          calc p₀ * (i₀.val + 1) ≤ 101 * (M * n / (i₀.val + 1)) * (i₀.val + 1) :=
                Nat.mul_le_mul_right _ hp₀_hi
            _ = 101 * (M * n / (i₀.val + 1) * (i₀.val + 1)) := by ring
            _ ≤ 101 * (M * n) := Nat.mul_le_mul_left 101 h1
            _ = 101 * M * n := by ring
        -- Inject {i ∈ U | j ∈ nbr i} into j.primeFactors via i ↦ j / (i.val + 1)
        have hcard_le_omega : (U.filter (fun i => j ∈ nbr i)).card ≤ j.primeFactors.card := by
          apply Finset.card_le_card_of_injOn (fun i => j / (i.val + 1))
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter] at hi
            simp only [nbr, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hi
            obtain ⟨_, p, ⟨_, hp_pr⟩, hp_eq⟩ := hi
            have hdiv_eq : j / (i.val + 1) = p := by
              rw [← hp_eq, Nat.mul_div_cancel _ (Nat.succ_pos i.val)]
            dsimp only
            rw [hdiv_eq]
            exact Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hp_pr, ⟨i.val + 1, hp_eq.symm⟩, by omega⟩)
          · intro i₁ hi₁ i₂ hi₂ heq
            dsimp only at heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
            simp only [nbr, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hi₁ hi₂
            obtain ⟨_, p₁, ⟨_, hp₁_pr⟩, hp₁_eq⟩ := hi₁
            obtain ⟨_, p₂, ⟨_, hp₂_pr⟩, hp₂_eq⟩ := hi₂
            have hd1 : j / (i₁.val + 1) = p₁ := by
              rw [← hp₁_eq, Nat.mul_div_cancel _ (Nat.succ_pos i₁.val)]
            have hd2 : j / (i₂.val + 1) = p₂ := by
              rw [← hp₂_eq, Nat.mul_div_cancel _ (Nat.succ_pos i₂.val)]
            have hp_eq : p₁ = p₂ := by rw [← hd1, ← hd2, heq]
            have hmul : p₁ * (i₁.val + 1) = p₁ * (i₂.val + 1) := by rw [hp₁_eq, ← hp₂_eq, hp_eq]
            have := Nat.eq_of_mul_eq_mul_left hp₁_pr.pos hmul
            exact Fin.ext (by omega)
        have hj_ge_J0 : J₀ ≤ j := le_trans (le_max_left J₀ 10000) (le_trans hn (by nlinarith))
        have homega := hJ₀ j hj_ge_J0
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 10000 ≤ n := le_trans (le_max_right J₀ 10000) hn
          positivity
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by nlinarith : 0 < j)
        -- Compare 5 * log j / log log j ≤ D = 19 * M^2 / log(M^2)
        have hlogj_ge : Real.log (n : ℝ) ≤ Real.log (j : ℝ) :=
          Real.log_le_log hn_pos (by exact_mod_cast (by nlinarith : n ≤ j))
        have hlogj_le : Real.log (j : ℝ) ≤ 2 * Real.log (n : ℝ) := by
          have hj_le_sq : (j : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
            have hM_lt_n : (101 * M : ℝ) ≤ (n : ℝ) := by
              have hsqrt : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
                rw [Real.sqrt_le_left (by linarith)]; nlinarith
              have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / 1000 := by
                have := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 2000 by positivity)
                have hlog2000 : Real.log 2000 < 8 := by
                  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
                  have h2 : (2.7 : ℝ) ^ (8 : ℕ) ≤ (Real.exp 1) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 8
                  rw [← Real.exp_nat_mul] at h2
                  norm_num at h2
                  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
                rw [Real.log_div hn_pos.ne' (by norm_num)] at this
                have hn10000 : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right J₀ 10000) hn
                linarith
              linarith
            calc (j : ℝ) ≤ (101 * M : ℝ) * (n : ℝ) := by exact_mod_cast hj_le
              _ ≤ (n : ℝ) * (n : ℝ) := by gcongr
              _ = (n : ℝ) ^ (2 : ℕ) := by ring
          calc Real.log (j : ℝ) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) := Real.log_le_log hj_pos hj_le_sq
            _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
        have hlogM2_le : Real.log ((M : ℝ) ^ 2) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
          have hM2_le : (M : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ (2 : ℕ) := by
            have hsqrt_ge : (30 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
              rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
            have hsq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) :=
              Real.sq_sqrt (by linarith)
            nlinarith
          calc Real.log ((M : ℝ) ^ 2) ≤ Real.log ((Real.log (n : ℝ)) ^ (2 : ℕ)) :=
                Real.log_le_log (by positivity) hM2_le
            _ = 2 * Real.log (Real.log (n : ℝ)) := by rw [Real.log_pow]; norm_num
        have hM2_ge : 4 * Real.log (n : ℝ) ≤ (M : ℝ) ^ 2 := by
          have hsq : (2 * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ (M : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hM_ge.le 2
          have hsq2 : (2 * Real.sqrt (Real.log (n : ℝ))) ^ 2 = 4 * Real.log (n : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          linarith
        have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
        have hloglogj_ge : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (j : ℝ)) :=
          Real.log_le_log (by linarith) hlogj_ge
        have hlogM2_pos : 0 < Real.log ((M : ℝ) ^ 2) := by
          apply Real.log_pos
          have : (11 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge11
          nlinarith
        have homega_le_D : 5 * Real.log (j : ℝ) / Real.log (Real.log (j : ℝ)) ≤ D := by
          calc 5 * Real.log (j : ℝ) / Real.log (Real.log (j : ℝ))
              ≤ 5 * (2 * Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ)) := by gcongr
            _ = 10 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by ring
            _ ≤ 38 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by gcongr; norm_num
            _ = 19 * (4 * Real.log (n : ℝ)) / (2 * Real.log (Real.log (n : ℝ))) := by ring
            _ ≤ 19 * ((M : ℝ) ^ 2) / Real.log ((M : ℝ) ^ 2) := by gcongr
        calc ((U.filter (fun i => j ∈ nbr i)).card : ℝ)
            ≤ (j.primeFactors.card : ℝ) := by exact_mod_cast hcard_le_omega
          _ ≤ 5 * Real.log (j : ℝ) / Real.log (Real.log (j : ℝ)) := homega
          _ ≤ D := homega_le_D
      -- Double counting: D * |U| ≤ ∑_{i ∈ U} |nbr i| = ∑_{j ∈ U.biUnion nbr} |{i ∈ U | j ∈ nbr i}| ≤ D * |U.biUnion nbr|
      have hdouble : ∑ i ∈ U, ((nbr i).card : ℝ) =
          ∑ j ∈ U.biUnion nbr, ((U.filter (fun i => j ∈ nbr i)).card : ℝ) := by
        norm_cast
        have h1 : ∑ i ∈ U, (nbr i).card = ∑ i ∈ U, ∑ j ∈ U.biUnion nbr, if j ∈ nbr i then 1 else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.card_filter]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun h => ⟨⟨i, hi, h⟩, h⟩, fun h => h.2⟩
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.card_filter]
      have hLHS : D * (U.card : ℝ) ≤ ∑ i ∈ U, ((nbr i).card : ℝ) := by
        calc D * (U.card : ℝ) = ∑ _i ∈ U, D := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ U, ((nbr i).card : ℝ) := Finset.sum_le_sum hdeg_left
      have hRHS : ∑ j ∈ U.biUnion nbr, ((U.filter (fun i => j ∈ nbr i)).card : ℝ) ≤
          D * ((U.biUnion nbr).card : ℝ) := by
        calc ∑ j ∈ U.biUnion nbr, ((U.filter (fun i => j ∈ nbr i)).card : ℝ)
            ≤ ∑ _j ∈ U.biUnion nbr, D := Finset.sum_le_sum hdeg_right
          _ = D * ((U.biUnion nbr).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hleR : (U.card : ℝ) ≤ ((U.biUnion nbr).card : ℝ) := by
        nlinarith
      exact_mod_cast hleR
    -- Apply Hall's Marriage Theorem on S1
    have hHall' : ∀ U : Finset {i : Fin n // i ∈ S1},
        U.card ≤ (U.biUnion (fun i => nbr i.val)).card := by
      intro U
      let U' : Finset (Fin n) := U.map ⟨Subtype.val, Subtype.val_injective⟩
      have hsub : U' ⊆ S1 := by
        intro x hx
        simp only [U', Finset.mem_map, Function.Embedding.coeFn_mk] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.property
      have hUcard : U.card = U'.card := (Finset.card_map _).symm
      have hbi : U.biUnion (fun i => nbr i.val) = U'.biUnion nbr := by
        ext x
        simp only [U', Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨a, ha, hx⟩; exact ⟨a.val, ⟨a, ha, rfl⟩, hx⟩
        · rintro ⟨b, ⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ha, hx⟩
      rw [hUcard, hbi]
      exact hHall U' hsub
    obtain ⟨g, hg_inj, hg_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective (fun i : {i : Fin n // i ∈ S1} => nbr i.val)).mp hHall'
    -- Define the full matching a : Fin n → ℕ
    refine ⟨fun i => if h : i ∈ S1 then g ⟨i, h⟩ else (n / (i.val + 1)) * (n / (i.val + 1) + 1) * (i.val + 1), ?_, ?_⟩
    · intro i₁ i₂ heq
      dsimp only at heq
      by_cases h₁ : i₁ ∈ S1 <;> by_cases h₂ : i₂ ∈ S1
      · simp only [dite_eq_left h₁, dite_eq_left h₂] at heq
        exact congrArg Subtype.val (hg_inj heq)
      · simp only [dite_eq_left h₁, dite_eq_right h₂] at heq
        -- g ⟨i₁, h₁⟩ > M * n, while Piece 2 ≤ M * n
        have hmem := hg_mem ⟨i₁, h₁⟩
        simp only [nbr, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hmem
        obtain ⟨p, ⟨⟨hp_lo, _⟩, _⟩, hp_eq⟩ := hmem
        have hgt : M * n < g ⟨i₁, h₁⟩ := by
          rw [← hp_eq]
          have := Nat.lt_div_mul_add (a := M * n) (b := i₁.val + 1) (Nat.succ_pos i₁.val)
          have hle : (M * n / (i₁.val + 1) + 1) * (i₁.val + 1) ≤ p * (i₁.val + 1) :=
            Nat.mul_le_mul_right _ hp_lo
          linarith
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h₂
        have hr_lt : n / (i₂.val + 1) < M := by
          rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos i₂.val)]
          have : n < (n / M + 1) * M := by
            have := Nat.lt_div_mul_add (a := n) (b := M) (by omega)
            linarith
          have : (n / M + 1) * M ≤ (i₂.val + 1) * M := Nat.mul_le_mul_right M h₂
          nlinarith
        have hle : (n / (i₂.val + 1)) * (n / (i₂.val + 1) + 1) * (i₂.val + 1) ≤ M * n := by
          have h1 : (n / (i₂.val + 1)) * (i₂.val + 1) ≤ n := Nat.div_mul_le_self _ _
          have h2 : n / (i₂.val + 1) + 1 ≤ M := hr_lt
          calc (n / (i₂.val + 1)) * (n / (i₂.val + 1) + 1) * (i₂.val + 1)
              = (n / (i₂.val + 1) + 1) * ((n / (i₂.val + 1)) * (i₂.val + 1)) := by ring
            _ ≤ M * n := Nat.mul_le_mul h2 h1
        omega
      · simp only [dite_eq_right h₁, dite_eq_left h₂] at heq
        have hmem := hg_mem ⟨i₂, h₂⟩
        simp only [nbr, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hmem
        obtain ⟨p, ⟨⟨hp_lo, _⟩, _⟩, hp_eq⟩ := hmem
        have hgt : M * n < g ⟨i₂, h₂⟩ := by
          rw [← hp_eq]
          have := Nat.lt_div_mul_add (a := M * n) (b := i₂.val + 1) (Nat.succ_pos i₂.val)
          have hle : (M * n / (i₂.val + 1) + 1) * (i₂.val + 1) ≤ p * (i₂.val + 1) :=
            Nat.mul_le_mul_right _ hp_lo
          linarith
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h₁
        have hr_lt : n / (i₁.val + 1) < M := by
          rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos i₁.val)]
          have : n < (n / M + 1) * M := by
            have := Nat.lt_div_mul_add (a := n) (b := M) (by omega)
            linarith
          have : (n / M + 1) * M ≤ (i₁.val + 1) * M := Nat.mul_le_mul_right M h₁
          nlinarith
        have hle : (n / (i₁.val + 1)) * (n / (i₁.val + 1) + 1) * (i₁.val + 1) ≤ M * n := by
          have h1 : (n / (i₁.val + 1)) * (i₁.val + 1) ≤ n := Nat.div_mul_le_self _ _
          have h2 : n / (i₁.val + 1) + 1 ≤ M := hr_lt
          calc (n / (i₁.val + 1)) * (n / (i₁.val + 1) + 1) * (i₁.val + 1)
              = (n / (i₁.val + 1) + 1) * ((n / (i₁.val + 1)) * (i₁.val + 1)) := by ring
            _ ≤ M * n := Nat.mul_le_mul h2 h1
        omega
      · simp only [dite_eq_right h₁, dite_eq_right h₂] at heq
        set r₁ := n / (i₁.val + 1)
        set r₂ := n / (i₂.val + 1)
        have hr1_pos : 1 ≤ r₁ := Nat.div_pos i₁.isLt (Nat.succ_pos _)
        have hr2_pos : 1 ≤ r₂ := Nat.div_pos i₂.isLt (Nat.succ_pos _)
        have h1_lo : r₁ * n < r₁ * (r₁ + 1) * (i₁.val + 1) := by
          have hlt0 := Nat.lt_div_mul_add (a := n) (b := i₁.val + 1) (Nat.succ_pos i₁.val)
          change n < r₁ * (i₁.val + 1) + (i₁.val + 1) at hlt0
          have hlt : n < (r₁ + 1) * (i₁.val + 1) := by linarith
          calc r₁ * n < r₁ * ((r₁ + 1) * (i₁.val + 1)) := Nat.mul_lt_mul_of_pos_left hlt hr1_pos
            _ = r₁ * (r₁ + 1) * (i₁.val + 1) := by ring
        have h1_hi : r₁ * (r₁ + 1) * (i₁.val + 1) ≤ (r₁ + 1) * n := by
          have hle : r₁ * (i₁.val + 1) ≤ n := Nat.div_mul_le_self _ _
          calc r₁ * (r₁ + 1) * (i₁.val + 1) = (r₁ + 1) * (r₁ * (i₁.val + 1)) := by ring
            _ ≤ (r₁ + 1) * n := Nat.mul_le_mul_left _ hle
        have h2_lo : r₂ * n < r₂ * (r₂ + 1) * (i₂.val + 1) := by
          have hlt0 := Nat.lt_div_mul_add (a := n) (b := i₂.val + 1) (Nat.succ_pos i₂.val)
          change n < r₂ * (i₂.val + 1) + (i₂.val + 1) at hlt0
          have hlt : n < (r₂ + 1) * (i₂.val + 1) := by linarith
          calc r₂ * n < r₂ * ((r₂ + 1) * (i₂.val + 1)) := Nat.mul_lt_mul_of_pos_left hlt hr2_pos
            _ = r₂ * (r₂ + 1) * (i₂.val + 1) := by ring
        have h2_hi : r₂ * (r₂ + 1) * (i₂.val + 1) ≤ (r₂ + 1) * n := by
          have hle : r₂ * (i₂.val + 1) ≤ n := Nat.div_mul_le_self _ _
          calc r₂ * (r₂ + 1) * (i₂.val + 1) = (r₂ + 1) * (r₂ * (i₂.val + 1)) := by ring
            _ ≤ (r₂ + 1) * n := Nat.mul_le_mul_left _ hle
        have hr_eq : r₁ = r₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (r₁ + 1) * n ≤ r₂ * n := Nat.mul_le_mul_right n hlt
            omega
          · have : (r₂ + 1) * n ≤ r₁ * n := Nat.mul_le_mul_right n hgt
            omega
        rw [hr_eq] at heq
        have hpos : 0 < r₂ * (r₂ + 1) := by positivity
        have := Nat.eq_of_mul_eq_mul_left hpos heq
        exact Fin.ext (by omega)
    · intro i
      dsimp only
      by_cases h : i ∈ S1
      · simp only [dite_eq_left h]
        have hmem := hg_mem ⟨i, h⟩
        simp only [nbr, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hmem
        obtain ⟨p, ⟨⟨hp_lo, hp_hi⟩, _⟩, hp_eq⟩ := hmem
        have hgt : M * n < g ⟨i, h⟩ := by
          rw [← hp_eq]
          have := Nat.lt_div_mul_add (a := M * n) (b := i.val + 1) (Nat.succ_pos i.val)
          have hle : (M * n / (i.val + 1) + 1) * (i.val + 1) ≤ p * (i.val + 1) :=
            Nat.mul_le_mul_right _ hp_lo
          linarith
        have hle : g ⟨i, h⟩ ≤ 101 * M * n := by
          rw [← hp_eq]
          have h1 : M * n / (i.val + 1) * (i.val + 1) ≤ M * n := Nat.div_mul_le_self _ _
          calc p * (i.val + 1) ≤ 101 * (M * n / (i.val + 1)) * (i.val + 1) :=
                Nat.mul_le_mul_right _ hp_hi
            _ = 101 * (M * n / (i.val + 1) * (i.val + 1)) := by ring
            _ ≤ 101 * (M * n) := Nat.mul_le_mul_left 101 h1
            _ = 101 * M * n := by ring
        have hn_pos : 0 < n := by
          have := le_trans (le_max_right J₀ 10000) hn; omega
        exact ⟨by nlinarith, by omega, ⟨p, by rw [← hp_eq, mul_comm]⟩⟩
      · simp only [dite_eq_right h]
        set r := n / (i.val + 1)
        have hr_pos : 1 ≤ r := Nat.div_pos i.isLt (Nat.succ_pos _)
        have hlo : r * n < r * (r + 1) * (i.val + 1) := by
          have hlt0 := Nat.lt_div_mul_add (a := n) (b := i.val + 1) (Nat.succ_pos i.val)
          change n < r * (i.val + 1) + (i.val + 1) at hlt0
          have hlt : n < (r + 1) * (i.val + 1) := by linarith
          calc r * n < r * ((r + 1) * (i.val + 1)) := Nat.mul_lt_mul_of_pos_left hlt hr_pos
            _ = r * (r + 1) * (i.val + 1) := by ring
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h
        have hr_lt : r < M := by
          rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos i.val)]
          have : n < (n / M + 1) * M := by
            have := Nat.lt_div_mul_add (a := n) (b := M) (by omega)
            linarith
          have : (n / M + 1) * M ≤ (i.val + 1) * M := Nat.mul_le_mul_right M h
          nlinarith
        have hhi : r * (r + 1) * (i.val + 1) ≤ M * n := by
          have h1 : r * (i.val + 1) ≤ n := Nat.div_mul_le_self _ _
          have h2 : r + 1 ≤ M := hr_lt
          calc r * (r + 1) * (i.val + 1) = (r + 1) * (r * (i.val + 1)) := by ring
            _ ≤ M * n := Nat.mul_le_mul h2 h1
        have hn_pos : 0 < n := by
          have := le_trans (le_max_right J₀ 10000) hn; omega
        exact ⟨by nlinarith, by nlinarith, dvd_mul_left (i.val + 1) (r * (r + 1))⟩
  have hmin := (isMinimalIntervalLength_minLen n n).2 _ htuple
  have hminR : (minLen n n : ℝ) ≤ 101 * (M : ℝ) * (n : ℝ) := by exact_mod_cast hmin
  have hsqrt_ge : (30 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]

/-! ### Step 5: Main Theorem -/

/-- Prove that $\max_m (f(n,m)-f(n,n)) \to \infty$.

This was proved by van Doorn [vD26], who obtained the stronger lower bound
$f(n,m)-f(n,n) \gg n\log n/\log\log n$ for a suitable $m=m(n)$ and all large $n$. -/
theorem erdos_711.parts.ii : ∀ B : ℕ, ∀ᶠ n in atTop,
    ∃ m Lm Ln : ℕ, IsMinimalIntervalLength n m Lm ∧
      IsMinimalIntervalLength n n Ln ∧ B ≤ Lm - Ln := by
  intro B
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp diagonal_lower_bound
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Choose k = ⌊(log n)^(3/10) / 20⌋₊; then k^2 * n ≍ n * (log n)^(3/5) ≫ 300 * n * √(log n) + B.
  have hdom : ∀ᶠ x : ℝ in atTop, 300 * Real.sqrt x + 1 < x ^ ((3 : ℝ) / 5) / 1000 := by
    have hge : ∀ᶠ x : ℝ in atTop, (400000 : ℝ) < x ^ ((1 : ℝ) / 10) :=
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_gt_atTop 400000
    filter_upwards [hge, eventually_ge_atTop (100 : ℝ)] with x hx hx100
    have hmul : Real.sqrt x * x ^ ((1 : ℝ) / 10) = x ^ ((3 : ℝ) / 5) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
      norm_num
    have hsqrt_ge : (10 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    nlinarith
  filter_upwards [diagonal_upper_bound, hlog.eventually hdom,
      hlog.eventually (eventually_ge_atTop (1000000 : ℝ)),
      eventually_ge_atTop (max N₀ (max B 10))] with n hup hdomn hlogn hn
  set x := Real.log (n : ℝ)
  set k : ℕ := ⌊x ^ ((3 : ℝ) / 10) / 20⌋₊
  have hk_ge : 2 ≤ k := by
    apply Nat.le_floor
    have h1 : (40 : ℝ) ^ (10 : ℕ) ≤ (1000000 : ℝ) ^ (3 : ℕ) := by norm_num
    have h2 : (40 : ℝ) ^ (10 : ℕ) ≤ x ^ (3 : ℕ) :=
      le_trans h1 (pow_le_pow_left₀ (by norm_num) hlogn 3)
    have h3 : ((40 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) ≤ (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    rw [← Real.rpow_natCast (40 : ℝ) 10, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast x 3, ← Real.rpow_mul (by positivity)] at h3
    norm_num at h3
    linarith
  have hk_le : (k : ℝ) ≤ x ^ ((3 : ℝ) / 10) / 20 := Nat.floor_le (by positivity)
  have hk_gt : x ^ ((3 : ℝ) / 10) / 20 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_ge_half : x ^ ((3 : ℝ) / 10) / 30 ≤ (k : ℝ) := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  have hkn_ge_N0 : N₀ ≤ k * n := by
    have : N₀ ≤ n := le_trans (le_max_left _ _) hn
    nlinarith
  have hlow_kn := hN₀ (k * n) hkn_ge_N0
  -- Show 2 * k^2 * n ≤ minLen (k * n) (k * n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 10 ≤ n := le_trans (le_trans (le_max_right B 10) (le_max_right N₀ _)) hn
    positivity
  have hlog_kn_ge : x ≤ Real.log ((k * n : ℕ) : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast (by nlinarith : n ≤ k * n))
  have hrpow_kn : x ^ ((3 : ℝ) / 10) ≤ (Real.log ((k * n : ℕ) : ℝ)) ^ ((3 : ℝ) / 10) :=
    Real.rpow_le_rpow (by linarith) hlog_kn_ge (by norm_num)
  have h2k2 : 2 * (k : ℝ) ^ 2 * (n : ℝ) ≤ (minLen (k * n) (k * n) : ℝ) := by
    have hknR : ((k * n : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) := by push_cast; rfl
    have h1 : 2 * (k : ℝ) ≤ x ^ ((3 : ℝ) / 10) / 10 := by linarith
    have h2 : 2 * (k : ℝ) ^ 2 * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) * x ^ ((3 : ℝ) / 10) / 10 := by
      have : 2 * (k : ℝ) * ((k : ℝ) * (n : ℝ)) ≤ (x ^ ((3 : ℝ) / 10) / 10) * ((k : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
    have h3 : (k : ℝ) * (n : ℝ) * x ^ ((3 : ℝ) / 10) / 10 ≤
        ((k * n : ℕ) : ℝ) * (Real.log ((k * n : ℕ) : ℝ)) ^ ((3 : ℝ) / 10) / 10 := by
      rw [hknR]
      have : (k : ℝ) * (n : ℝ) * x ^ ((3 : ℝ) / 10) ≤
          (k : ℝ) * (n : ℝ) * (Real.log ((k * n : ℕ) : ℝ)) ^ ((3 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left hrpow_kn (by positivity)
      rw [hknR] at this
      linarith
    linarith
  -- Transfer inequality: k * n + minLen (k*n) (k*n) ≤ k^2 * n + minLen n (k^2 * n)
  have htr := van_doorn_transfer (k := k) (n := n) (by omega)
  have htrR : (k : ℝ) * (n : ℝ) + (minLen (k * n) (k * n) : ℝ) ≤
      (k : ℝ) ^ 2 * (n : ℝ) + (minLen n (k ^ 2 * n) : ℝ) := by exact_mod_cast htr
  -- Hence minLen n (k^2 * n) ≥ k^2 * n ≥ n * x^(3/5) / 900 > 300 * n * √x + n ≥ minLen n n + B
  have hk2n_ge : (n : ℝ) * x ^ ((3 : ℝ) / 5) / 1000 ≤ (k : ℝ) ^ 2 * (n : ℝ) := by
    have hsq : (x ^ ((3 : ℝ) / 10) / 30) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk_ge_half 2
    have hpow : (x ^ ((3 : ℝ) / 10)) ^ (2 : ℕ) = x ^ ((3 : ℝ) / 5) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
    have : (x ^ ((3 : ℝ) / 10) / 30) ^ 2 = x ^ ((3 : ℝ) / 5) / 900 := by
      rw [div_pow, hpow]; norm_num
    rw [this] at hsq
    have : x ^ ((3 : ℝ) / 5) / 1000 ≤ x ^ ((3 : ℝ) / 5) / 900 := by
      have : (0 : ℝ) ≤ x ^ ((3 : ℝ) / 5) := by positivity
      linarith
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hB_le_n : (B : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_left B 10) (le_max_right N₀ _)) hn
  have hdiffR : (minLen n n : ℝ) + (B : ℝ) ≤ (minLen n (k ^ 2 * n) : ℝ) := by
    have h1 : (k : ℝ) ^ 2 * (n : ℝ) ≤ (minLen n (k ^ 2 * n) : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) * (n : ℝ) by positivity]
    have h2 : 300 * (n : ℝ) * Real.sqrt x + (n : ℝ) < (n : ℝ) * x ^ ((3 : ℝ) / 5) / 1000 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 10 ≤ n := le_trans (le_trans (le_max_right B 10) (le_max_right N₀ _)) hn
        positivity
      nlinarith
    linarith
  have hdiff : minLen n n + B ≤ minLen n (k ^ 2 * n) := by exact_mod_cast hdiffR
  exact ⟨k ^ 2 * n, minLen n (k ^ 2 * n), minLen n n,
    isMinimalIntervalLength_minLen n (k ^ 2 * n),
    isMinimalIntervalLength_minLen n n, by omega⟩

end Erdos711

import Mathlib

open PowerSeries

/-- The product of the factors `1 + q ^ (a + 2 * j)` over `j < n`, the q-Pochhammer symbol
`(-q ^ a; q ^ 2)_n` as an integer power series. -/
noncomputable def plusPoch (a n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 + X ^ (a + 2 * j))

/-- The product of the factors `1 - q ^ (a + 2 * j)` over `j < n`, the q-Pochhammer symbol
`(q ^ a; q ^ 2)_n` as an integer power series. -/
noncomputable def minusPoch (a n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 - X ^ (a + 2 * j))

/-- The inverse of an integer power series whose coefficient of degree zero is one. -/
noncomputable def invOne (f : PowerSeries ℤ) : PowerSeries ℤ :=
  invOfUnit f 1

/-- The summand `q ^ (2n+1) (-q ^ (2n+2k), q ^ (2n+2); q ^ 2)_∞ / (q ^ (2n+1), -q ^ (2n+1); q ^ 2)_∞`
of `G_k(q)`, keeping the factors with index at most `N`. Every factor of degree at most `N` is
kept, and the omitted factors do not change any coefficient of degree at most `N`. -/
noncomputable def gTerm (k N n : ℕ) : PowerSeries ℤ :=
  X ^ (2 * n + 1) * plusPoch (2 * n + 2 * k) (N + 1) * minusPoch (2 * n + 2) (N + 1) *
    invOne (minusPoch (2 * n + 1) (N + 1) * plusPoch (2 * n + 1) (N + 1))

/-- The coefficient `G(k, N)` of `q ^ N` in `G_k(q)`, the sum of the summands over all `n ≥ 0`;
a summand with `2n + 1 > N` has no term of degree at most `N`. -/
noncomputable def gCoeff (k N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (N + 1), coeff N (gTerm k N n)

/-- `N_k`, the least common multiple of the odd numbers `1, 3, …, 2k - 3`. -/
def periodBase (k : ℕ) : ℕ :=
  (Finset.range (k - 1)).lcm fun i => 2 * i + 1

/-- Remark 1 of the selected edition: the coefficients of `G_5(q)` have period 70, whereas
`2 N_5 = 210`. -/
def wishpool_target_prop : Prop :=
  (∀ n : ℕ, gCoeff 5 (n + 70) = gCoeff 5 n) ∧ 2 * periodBase 5 = 210

import Mathlib
import Target

open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology

namespace SignedPartitions

abbrev PS := PowerSeries ℤ

noncomputable def factor (s : ℤ) (e : ℕ) : PS := 1 + C s * X ^ e

noncomputable def tailProduct (s : ℤ) (a b : ℕ) : PS :=
  ∏' j : ℕ, factor s (a + b * j)

theorem multipliable_factor (s : ℤ) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    Multipliable (fun j : ℕ => factor s (a + b * j)) := by
  unfold factor
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  have hm' : n < a + b * m := by nlinarith
  have bound : ((a + b * m : ℕ) : ℕ∞) ≤ (C s * X ^ (a + b * m) : PS).order := by
    rw [← order_X_pow (R := ℤ)]
    exact (le_add_of_nonneg_left bot_le).trans (le_order_mul _ _)
  exact (by exact_mod_cast hm' : (n : ℕ∞) < (a + b * m : ℕ)).trans_le bound

theorem tail_split (s : ℤ) {a b : ℕ} (hb : 0 < b) :
    tailProduct s a b = factor s a * tailProduct s (a + b) b := by
  have shift : (fun j : ℕ => factor s (a + b * (j + 1))) =
      (fun j : ℕ => factor s ((a + b) + b * j)) := by
    funext j
    congr 1
    ring
  have h : HasProd (fun j : ℕ => factor s (a+b*(j+1))) (tailProduct s (a+b) b) := by
    rw [shift]
    exact (multipliable_factor s (a+b) hb).hasProd
  exact (HasProd.zero_mul (f := fun j : ℕ => factor s (a+b*j)) h).tprod_eq

theorem constant_tail (s : ℤ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    constantCoeff (tailProduct s a b) = 1 := by
  rw [tailProduct, (multipliable_factor s a hb).map_tprod _
    (PowerSeries.WithPiTopology.continuous_constantCoeff ℤ)]
  have term (j : ℕ) : constantCoeff (factor s (a + b*j)) = 1 := by
    simp [factor, map_add, map_mul, map_pow, zero_pow (by omega : a + b*j ≠ 0)]
  simp [term]

theorem even_factor (a : ℕ) :
    factor (-1) a * factor 1 a = factor (-1) (2*a) := by
  simp only [factor, map_neg, map_one, neg_mul, one_mul]
  rw [Nat.mul_comm 2 a, pow_mul, pow_two]
  ring

theorem even_tail (a b : ℕ) (hb : 0 < b) :
    tailProduct (-1) a b * tailProduct 1 a b = tailProduct (-1) (2*a) (2*b) := by
  rw [tailProduct,tailProduct,tailProduct,
    ← (multipliable_factor (-1) a hb).tprod_mul (multipliable_factor 1 a hb)]
  apply tprod_congr
  intro j
  rw [even_factor]
  congr 1
  ring

def agrees (N : ℕ) (p q : PS) : Prop := ∀ d < N, coeff d p = coeff d q

theorem agrees_iff {N : ℕ} {p q : PS} :
    agrees N p q ↔ (X : PS) ^ N ∣ p - q := by
  simp only [agrees, X_pow_dvd_iff, map_sub, sub_eq_zero]

theorem agrees_mul {N : ℕ} {p p' q q' : PS} (hp : agrees N p p') (hq : agrees N q q') :
    agrees N (p * q) (p' * q') := by
  intro d hd
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro z hz
  have add := mem_antidiagonal.mp hz
  rw [hp _ (by omega),hq _ (by omega)]

theorem agrees_inverse {N : ℕ} {p q : PS} (hp : constantCoeff p = 1) (hq : constantCoeff q = 1)
    (h : agrees N p q) : agrees N (invOne p) (invOne q) := by
  have ip : p * invOne p = 1 := mul_invOfUnit p 1 (by simpa using hp)
  have iq : q * invOne q = 1 := mul_invOfUnit q 1 (by simpa using hq)
  have identity : invOne p - invOne q = (p - q) * (-(invOne p * invOne q)) := by
    calc
      _ = (q * invOne q) * invOne p - (p * invOne p) * invOne q := by rw [ip,iq,one_mul,one_mul]
      _ = _ := by ring
  rw [agrees_iff,identity]
  exact dvd_mul_of_dvd_left (agrees_iff.mp h) _

theorem prefix_agrees (s : ℤ) (a : ℕ) {b N L : ℕ} (hb : 0 < b) (hL : N ≤ a + b*L) :
    agrees N (tailProduct s a b) (∏ j ∈ range L, factor s (a + b*j)) := by
  intro d hd
  have converge := (PowerSeries.WithPiTopology.continuous_coeff ℤ d).continuousAt.tendsto.comp
    (multipliable_factor s a hb).hasProd.tendsto_prod_nat
  apply tendsto_nhds_unique converge
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop L] with M hM
  let P := ∏ j ∈ range L, factor s (a+b*j)
  let other := range M \ range L
  have sup : range L ⊆ range M := range_mono hM
  have split : (∏ j ∈ range M, factor s (a+b*j)) =
      P * ∏ j ∈ other, factor s (a+b*j) := by
    rw [← prod_sdiff sup]
    exact mul_comm _ _
  change coeff d P = coeff d (∏ j ∈ range M, factor s (a+b*j))
  rw [split]
  symm
  simp_rw [factor, ← sub_neg_eq_add]
  apply coeff_mul_prod_one_sub_of_lt_order
  intro i hi
  have li : L ≤ i := Nat.le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h))
  have di : d < a + b*i := by nlinarith
  rw [order_neg]
  have bound : ((a + b * i : ℕ) : ℕ∞) ≤ (C s * X ^ (a + b * i) : PS).order := by
    rw [← order_X_pow (R := ℤ)]
    exact (le_add_of_nonneg_left bot_le).trans (le_order_mul _ _)
  exact (by exact_mod_cast di : (d : ℕ∞) < (a + b * i : ℕ)).trans_le bound

end SignedPartitions

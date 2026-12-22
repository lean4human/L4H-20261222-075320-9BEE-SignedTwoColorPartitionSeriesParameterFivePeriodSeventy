import Mathlib
import Target
import TailProducts

open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology

namespace SignedPartitions

noncomputable def denominator (n : ℕ) : PS := tailProduct (-1) (4*n+2) 4

noncomputable def ratio (k n : ℕ) : PS :=
  tailProduct 1 (2*n+2*k) 2 * tailProduct (-1) (2*n+2) 2 * invOne (denominator n)

noncomputable def summand (k n : ℕ) : PS := X ^ (2*n+1) * ratio k n

noncomputable def G (k : ℕ) : PS := ∑' n : ℕ, summand k n

noncomputable def boundary (k n : ℕ) : PS := (1-X^(2*n)) * ratio k n

theorem denominator_const (n : ℕ) : constantCoeff (denominator n) = 1 :=
  constant_tail (-1) (by omega) (by decide)

theorem ratio_k (k n : ℕ) :
    ratio k n = (1+X^(2*n+2*k)) * ratio (k+1) n := by
  unfold ratio
  conv_lhs => rw [tail_split 1 (a := 2*n+2*k) (b := 2) (by decide)]
  have exp : 2*n+2*k+2 = 2*n+2*(k+1) := by omega
  rw [exp]
  simp only [factor,map_one,one_mul]
  ring

theorem ratio_n (k n : ℕ) :
    (1-X^(2*n+2)) * ratio k (n+1) = (1-X^(4*n+2)) * ratio (k+1) n := by
  unfold ratio
  have even : 2*(n+1)+2 = 2*n+2+2 := by omega
  have plus : 2*(n+1)+2*k = 2*n+2*(k+1) := by omega
  rw [plus,even]
  conv_rhs => rw [tail_split (-1) (a := 2*n+2) (b := 2) (by decide)]
  have fact : denominator n = (1-X^(4*n+2)) * denominator (n+1) := by
    unfold denominator
    conv_lhs => rw [tail_split (-1) (a := 4*n+2) (b := 4) (by decide)]
    simp only [factor,map_neg,map_one,neg_mul,one_mul,sub_eq_add_neg]
    rw [show 4*n+2+4 = 4*(n+1)+2 by omega]
  have mul_inv : (1-X^(4*n+2)) * invOne (denominator n) = invOne (denominator (n+1)) := by
    have h1 : denominator n * invOne (denominator n) = 1 :=
      mul_invOfUnit _ 1 (by simpa using denominator_const n)
    have h2 : denominator (n+1) * invOne (denominator (n+1)) = 1 :=
      mul_invOfUnit _ 1 (by simpa using denominator_const (n+1))
    calc
      _ = invOne (denominator (n+1)) * (denominator n * invOne (denominator n)) := by
        rw [fact]
        calc
          _ = (denominator (n+1) * invOne (denominator (n+1))) *
              ((1-X^(4*n+2)) * invOne ((1-X^(4*n+2)) * denominator (n+1))) := by rw [h2,one_mul]
          _ = _ := by ring
      _ = _ := by rw [h1,mul_one]
  simp only [factor,map_neg,map_one,neg_mul,one_mul,← sub_eq_add_neg]
  rw [← mul_inv]
  ring

theorem boundary_step (k n : ℕ) (hk : 1 ≤ k) :
    (1-X^(4*k-2)) * summand (k+1) n - (1-X^(2*k-2))*summand k n =
      X^(2*k-1) * (boundary k (n+1) - boundary k n) := by
  unfold summand boundary
  rw [show 2*(n+1) = 2*n+2 by omega, ratio_n k n, ratio_k k n]
  rw [show (X : PS)^(4*k-2) = X^(2*k-2) * X^(2*k) by rw [← pow_add]; congr 1; omega,
      show (X : PS)^(2*k) = X^(2*k-2) * X^2 by rw [← pow_add]; congr 1; omega,
      show (X : PS)^(2*n+1) = X^(2*n)*X by rw [← pow_succ],
      show (X : PS)^(2*k-1) = X^(2*k-2)*X by rw [← pow_succ]; congr 1; omega,
      show (X : PS)^(4*n+2) = X^(2*n)*X^(2*n)*X^2 by
        rw [← pow_add, ← pow_add]; congr 1; omega,
      show (X : PS)^(2*n+2*k) = X^(2*n)*(X^(2*k-2)*X^2) by
        rw [← pow_add,← pow_add]; congr 1; omega]
  ring

theorem summand_coeff_zero (k n d : ℕ) (hd : d < 2*n+1) :
    coeff d (summand k n) = 0 := by
  rw [summand, coeff_X_pow_mul', ite_eq_right (by omega)]

theorem summable_summand (k : ℕ) : Summable (summand k) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  refine (Set.finite_Iic d).subset ?_
  intro n hn
  by_contra ht
  exact hn (summand_coeff_zero k n d (by change ¬n ≤ d at ht; omega))

theorem G_prefix (k L : ℕ) :
    agrees L (G k) (∑ n ∈ range L, summand k n) := by
  intro d hd
  rw [G, (summable_summand k).map_tsum (coeff d)
    (PowerSeries.WithPiTopology.continuous_coeff ℤ d), map_sum]
  apply tsum_eq_sum
  intro n hn
  exact summand_coeff_zero k n d (by rw [mem_range] at hn; omega)

theorem ratio_prefix_of_large (k n L : ℕ) (le : L ≤ 2*n) :
    agrees L (ratio k n) 1 := by
  have a := prefix_agrees 1 (2*n+2*k) (b := 2) (N := L) (L := 0) (by decide) (by omega)
  have b := prefix_agrees (-1) (2*n+2) (b := 2) (N := L) (L := 0) (by decide) (by omega)
  have c := prefix_agrees (-1) (4*n+2) (b := 4) (N := L) (L := 0) (by decide) (by omega)
  simp only [range_zero,prod_empty] at a b c
  have inv := agrees_inverse (denominator_const n) (constantCoeff_one (R := ℤ)) c
  have oneInv : invOne 1 = (1 : PS) := by
    simpa [invOne] using (mul_invOfUnit (1 : PS) 1 (by simp))
  simpa only [ratio,oneInv,mul_one] using agrees_mul (agrees_mul a b) inv

theorem boundary_prefix_of_large (k n L : ℕ) (le : L ≤ 2*n) :
    agrees L (boundary k n) 1 := by
  have factorEq : agrees L (1-X^(2*n)) 1 := by
    intro d hd
    rw [map_sub,coeff_X_pow,ite_eq_right (by omega),sub_zero]
  simpa only [boundary,one_mul] using agrees_mul factorEq (ratio_prefix_of_large k n L le)

theorem G_recurrence (k : ℕ) (hk : 1 ≤ k) :
    (1-X^(4*k-2)) * G (k+1) - (1-X^(2*k-2)) * G k = (X : PS)^(2*k-1) := by
  ext d
  let L := d + 1
  let old := ∑ n ∈ range L, summand k n
  let new := ∑ n ∈ range L, summand (k+1) n
  have a := agrees_mul (fun _ _ => rfl : agrees L (1-X^(4*k-2)) (1-X^(4*k-2))) (G_prefix (k+1) L)
  have b := agrees_mul (fun _ _ => rfl : agrees L (1-X^(2*k-2)) (1-X^(2*k-2))) (G_prefix k L)
  have step : (1-X^(4*k-2)) * new - (1-X^(2*k-2)) * old =
      X^(2*k-1) * boundary k L := by
    simp only [new,old,mul_sum,← sum_sub_distrib]
    simp_rw [boundary_step k _ hk]
    rw [← mul_sum, sum_range_sub, show boundary k 0 = 0 by simp [boundary], sub_zero]
  have c := agrees_mul (fun _ _ => rfl : agrees L (X^(2*k-1)) (X^(2*k-1)))
    (boundary_prefix_of_large k L L (by dsimp [L]; omega))
  change _ = coeff d ((X : PS)^(2*k-1))
  rw [map_sub, a d (by dsimp [L]; omega), b d (by dsimp [L]; omega), ← map_sub, step,
    c d (by dsimp [L]; omega), mul_one]

end SignedPartitions

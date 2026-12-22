import Target
import SignedSeries

open PowerSeries Finset SignedPartitions

theorem SignedPartitions.plus_prefix (a N : ℕ) :
    (∏ j ∈ range N, factor 1 (a+2*j)) = plusPoch a N := by
  simp [factor,plusPoch]

theorem SignedPartitions.minus_prefix (a N : ℕ) :
    (∏ j ∈ range N, factor (-1) (a+2*j)) = minusPoch a N := by
  simp [factor,minusPoch,sub_eq_add_neg]

theorem SignedPartitions.prefix_const (a : ℕ) {b : ℕ} (ha : 0 < a) (s : ℤ) (N : ℕ) :
    constantCoeff (∏ j ∈ range N, factor s (a+b*j)) = 1 := by
  rw [map_prod]
  have h (j : ℕ) : constantCoeff (factor s (a + b*j)) = 1 := by
    simp [factor, map_pow, zero_pow (by omega : a+b*j ≠ 0)]
  simp [h]

theorem SignedPartitions.summand_agrees (k N n : ℕ) :
    agrees (N+1) (summand k n) (gTerm k N n) := by
  have a := prefix_agrees 1 (2*n+2*k) (b := 2) (N := N+1) (L := N+1) (by decide) (by omega)
  have b := prefix_agrees (-1) (2*n+2) (b := 2) (N := N+1) (L := N+1) (by decide) (by omega)
  have c := prefix_agrees (-1) (2*n+1) (b := 2) (N := N+1) (L := N+1) (by decide) (by omega)
  have d := prefix_agrees 1 (2*n+1) (b := 2) (N := N+1) (L := N+1) (by decide) (by omega)
  have dconst : constantCoeff (minusPoch (2*n+1) (N+1) * plusPoch (2*n+1) (N+1)) = 1 := by
    rw [map_mul,← minus_prefix,← plus_prefix,prefix_const _ (by omega),prefix_const _ (by omega),one_mul]
  have den : agrees (N+1) (denominator n) (minusPoch (2*n+1) (N+1) * plusPoch (2*n+1) (N+1)) := by
    have h := agrees_mul c d
    rw [minus_prefix,plus_prefix,even_tail _ _ (by decide)] at h
    simpa only [denominator, show 2 * (2*n+1) = 4*n+2 by omega] using h
  have numerator := agrees_mul a b
  rw [plus_prefix,minus_prefix] at numerator
  have inv := agrees_inverse (denominator_const n) dconst den
  have hprefix := agrees_mul (fun _ _ => rfl : agrees (N+1) (X^(2*n+1)) (X^(2*n+1)))
    (agrees_mul numerator inv)
  simpa only [summand,ratio,gTerm,mul_assoc] using hprefix

theorem SignedPartitions.coeff_G (k N : ℕ) : coeff N (G k) = gCoeff k N := by
  rw [G_prefix k (N+1) N (by omega), gCoeff, map_sum]
  apply sum_congr rfl
  intro n _
  exact summand_agrees k N n N (by omega)

noncomputable def SignedPartitions.cycleNumerator : PS :=
  X + X^3 + X^13 + X^15 + X^23 + X^29 + X^33 + X^43 + X^43 + X^53 + X^57 + X^63

theorem SignedPartitions.G5_rational :
    (1-X^10)*(1-X^14)*G 5 = (X : PS) + X^3 - X^11 - X^17 := by
  have h1 := G_recurrence 1 (by decide)
  have h2 := G_recurrence 2 (by decide)
  have h3 := G_recurrence 3 (by decide)
  have h4 := G_recurrence 4 (by decide)
  norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,pow_zero,pow_one,sub_self,zero_mul,sub_zero] at h1 h2 h3 h4
  have h2' : (1-X^6)*G 3 = X + X^3 := by
    linear_combination h2 + h1
  linear_combination (1-X^10)*h4 + (1-X^6)*h3 + (1-X^4)*h2'

theorem SignedPartitions.G5_period_series : (1-X^70)*G 5 = cycleNumerator := by
  have zero : (1-X^10)*(1-X^14) ≠ (0 : PS) := by
    intro h
    have hc := congrArg (constantCoeff (R := ℤ)) h
    norm_num [map_mul,map_sub,map_pow] at hc
  apply mul_left_cancel₀ zero
  calc
    _ = (1-X^70)*((1-X^10)*(1-X^14)*G 5) := by ring
    _ = _ := by rw [G5_rational]; unfold cycleNumerator; ring

theorem wishpool_solution : wishpool_target_prop := by
  change (∀ n : ℕ, gCoeff 5 (n + 70) = gCoeff 5 n) ∧ _
  refine ⟨fun n => ?_,by decide⟩
  have eq := congrArg (coeff (n+70) (R := ℤ)) G5_period_series
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul] at eq
  have zero : coeff (n+70) cycleNumerator = 0 := by
    simp [cycleNumerator,coeff_X_pow,coeff_X,show n+70 ≠ 1 by omega,
      show n+70 ≠ 3 by omega,show n+70 ≠ 13 by omega,show n+70 ≠ 15 by omega,
      show n+70 ≠ 23 by omega,show n+70 ≠ 29 by omega,show n+70 ≠ 33 by omega,
      show n+70 ≠ 43 by omega,show n+70 ≠ 53 by omega,show n+70 ≠ 57 by omega,
      show n+70 ≠ 63 by omega]
  rw [zero] at eq
  exact (coeff_G 5 (n+70)).symm.trans ((sub_eq_zero.mp eq).trans (coeff_G 5 n))

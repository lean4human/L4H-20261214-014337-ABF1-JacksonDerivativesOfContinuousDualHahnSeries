import Target

open private pochhammer qFactorial qBinomial cdhDiagonal cdhFactor continuousDualHahn
  connectionDenominator askeyWilson cdhSeriesTerm cdhGenerating cdhJacksonIterate
  conjectureDenominator from Target

private noncomputable def hahn := continuousDualHahn (1 / 2) (1 / 2) (1 / 2) 0 0

private theorem hahn_zero : hahn 0 = 1 := rfl

private theorem hahn_one : hahn 1 = -(11 / 8) := by
  norm_num [hahn, continuousDualHahn, cdhDiagonal]

private theorem hahn_two : hahn 2 = -(1 / 4) := by
  norm_num [hahn, continuousDualHahn, cdhDiagonal, cdhFactor]

private theorem hahn_step (k : ℕ) : hahn (k + 3) = -hahn (k + 1) := by
  unfold hahn
  change continuousDualHahn _ _ _ _ _ ((k + 1) + 2) = _
  rw [continuousDualHahn]
  simp [cdhDiagonal, cdhFactor, zero_pow (Nat.succ_ne_zero k)]

private theorem hahn_bound (k : ℕ) : |hahn k| ≤ 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | k
    · norm_num [hahn_zero]
    · norm_num [hahn_one]
    · norm_num [hahn_two]
    · rw [hahn_step, abs_neg]
      exact ih (k + 1) (by omega)

private theorem series_term (t : ℝ) (k : ℕ) :
    cdhSeriesTerm (1 / 2) (1 / 2) (1 / 2) 0 0 t k = t ^ k * hahn k := by
  have hp : pochhammer 0 0 k = 1 := by simp [pochhammer]
  simp [cdhSeriesTerm, hp, hahn]

private theorem series_summable {t : ℝ} (ht : |t| < 1) :
    Summable (cdhSeriesTerm (1 / 2) (1 / 2) (1 / 2) 0 0 t) := by
  have habs : abs (abs t) < 1 := by simpa using ht
  apply ((summable_geometric_of_abs_lt_one habs).mul_left 2).of_norm_bounded
  intro k
  rw [series_term, Real.norm_eq_abs, abs_mul, abs_pow, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (hahn_bound k) (by positivity)

private theorem generating_formula {t : ℝ} (ht : |t| < 1) :
    cdhGenerating (1 / 2) (1 / 2) (1 / 2) 0 0 t =
      1 + (-(11 / 8) * t - (1 / 4) * t^2) / (1 + t^2) := by
  let f := cdhSeriesTerm (1 / 2) (1 / 2) (1 / 2) 0 0 t
  let tail : ℝ := ∑' k : ℕ, f (k + 1)
  have hs : Summable f := series_summable ht
  have hsTail : Summable (fun k : ℕ => f (k + 1)) := (summable_nat_add_iff 1).mpr hs
  have shift (k : ℕ) : f (k + 2 + 1) = -(t ^ 2) * f (k + 1) := by
    dsimp [f]
    rw [series_term, series_term, show k + 2 + 1 = k + 3 by omega, hahn_step,
      show k + 3 = (k + 1) + 2 by omega, pow_add]
    ring
  have htail := hsTail.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htail
  simp_rw [shift, tsum_mul_left] at htail
  change f 1 + f 2 + -(t ^ 2) * tail = tail at htail
  have first : f 1 = t * (-(11 / 8)) := by
    dsimp only [f]
    rw [series_term, hahn_one, pow_one]
  have second : f 2 = t ^ 2 * (-(1 / 4)) := by
    dsimp only [f]
    rw [series_term, hahn_two]
  rw [first, second] at htail
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hsolve : tail = (-(11 / 8) * t - (1 / 4) * t^2) / (1 + t^2) := by
    apply (eq_div_iff hden).mpr
    linear_combination -htail
  have hzero : f 0 = 1 := by
    dsimp only [f]
    rw [series_term, hahn_zero, pow_zero, mul_one]
  change (∑' k : ℕ, f k) = _
  rw [hs.tsum_eq_zero_add, hzero, show (∑' k : ℕ, f (k + 1)) = tail by rfl, hsolve]

/-- The generating function in the proof of Proposition 3 omits the linear term below. -/
private theorem zeroBaseJackson_generating_difference {t : ℝ} (ht : |t| < 1) :
    cdhGenerating (1 / 2) (1 / 2) (1 / 2) 0 0 t =
      (1 - t / 2) ^ 3 / (1 + t ^ 2) + t / 8 := by
  rw [generating_formula ht]
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- At degree two, the published quotient fails by precisely the extra linear term. -/
private theorem zeroBaseJackson_degree_two :
    cdhJacksonIterate (1 / 2) (1 / 2) (1 / 2) 0 0 2 (1 / 2) = 7 / 20 ∧
    askeyWilson (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 0 2 /
      conjectureDenominator (1 / 2) (1 / 2) (1 / 2) 0 (1 / 2) 2 *
      cdhGenerating (1 / 2) (1 / 2) (1 / 2) 0 0 (1 / 2) = 56 / 135 ∧
    conjectureDenominator (1 / 2) (1 / 2) (1 / 2) 0 (1 / 2) 2 ≠ 0 ∧
    (∀ i ≤ 2, connectionDenominator (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 2 i ≠ 0) ∧
    (∀ j ≤ 2, Summable (cdhSeriesTerm (1 / 2) (1 / 2) (1 / 2) 0 0 (0 ^ j * (1 / 2)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have f0 := generating_formula (t := 0) (by norm_num)
    have fh := zeroBaseJackson_generating_difference (t := 1 / 2) (by norm_num)
    norm_num only [cdhJacksonIterate, ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
      zero_mul, ite_true, ite_false, f0, fh]
    norm_num [continuousDualHahn, cdhDiagonal]
  · rw [generating_formula (by norm_num)]
    norm_num [askeyWilson, cdhDiagonal, continuousDualHahn, cdhFactor, conjectureDenominator,
      connectionDenominator, qBinomial, qFactorial, pochhammer, Finset.sum_range_succ,
      Finset.prod_range_succ]
  · norm_num [conjectureDenominator, pochhammer, Finset.prod_range_succ]
  · intro i hi
    interval_cases i <;>
      norm_num [connectionDenominator, pochhammer, Finset.prod_range_succ]
  · intro j hj
    apply series_summable
    interval_cases j <;> norm_num


/-- The printed identity already fails at base zero, with all three parameters equal to one half. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  obtain ⟨left_value, right_value, denominator, connection, summable⟩ :=
    zeroBaseJackson_degree_two
  have equality := conjecture (1 / 2) (1 / 2) (1 / 2) 0 0 (1 / 2) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    denominator connection summable
  norm_num only [sub_zero, one_pow, one_mul] at equality
  rw [left_value, right_value] at equality
  norm_num at equality

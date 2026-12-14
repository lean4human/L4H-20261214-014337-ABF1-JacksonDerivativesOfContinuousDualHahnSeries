import Target

open private pochhammer qFactorial qBinomial cdhDiagonal continuousDualHahn
  connectionDenominator askeyWilson cdhSeriesTerm cdhGenerating cdhJacksonIterate
  conjectureDenominator from Target

private theorem series_at_zero (j : ℕ) :
    HasSum (cdhSeriesTerm 0 0 0 (1 / 2) (1 / 2) ((1 / 2) ^ j * 0)) 1 := by
  have h : cdhSeriesTerm 0 0 0 (1 / 2) (1 / 2) ((1 / 2) ^ j * 0) =
      fun i => if i = 0 then 1 else 0 := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [cdhSeriesTerm, pochhammer, continuousDualHahn]
    · simp [cdhSeriesTerm, hi, zero_pow hi]
  rw [h]
  exact hasSum_ite_eq 0 1

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hd : conjectureDenominator 0 0 0 (1 / 2) 0 1 ≠ 0 := by
    simp [conjectureDenominator, pochhammer]
  have hconn (i : ℕ) (hi : i ≤ 1) :
      connectionDenominator 0 0 0 0 (1 / 2) 1 i ≠ 0 := by
    interval_cases i <;> norm_num [connectionDenominator, pochhammer]
  have hsum (j : ℕ) (_ : j ≤ 1) :
      Summable (cdhSeriesTerm 0 0 0 (1 / 2) (1 / 2) ((1 / 2) ^ j * 0)) :=
    (series_at_zero j).summable
  have heq := h 0 0 0 (1 / 2) (1 / 2) 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd hconn hsum
  have hg : cdhGenerating 0 0 0 (1 / 2) (1 / 2) 0 = 1 := by
    simpa [cdhGenerating] using (series_at_zero 0).tsum_eq
  rw [hg] at heq
  norm_num [cdhJacksonIterate, continuousDualHahn, cdhDiagonal, askeyWilson,
    conjectureDenominator, connectionDenominator, qBinomial, qFactorial, pochhammer,
    Finset.sum_range_succ, Finset.prod_range_succ] at heq

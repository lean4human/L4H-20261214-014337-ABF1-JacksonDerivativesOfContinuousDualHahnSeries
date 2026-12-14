import Mathlib

open scoped BigOperators

private noncomputable def pochhammer (z q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - z * q ^ j)

private noncomputable def qFactorial (q : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), q ^ j

private noncomputable def qBinomial (q : ℝ) (n i : ℕ) : ℝ :=
  if i ≤ n then qFactorial q n / (qFactorial q i * qFactorial q (n - i)) else 0

/-- The diagonal coefficient in (1.5), with its removable value at `n = q = 0`. -/
private noncomputable def cdhDiagonal (a b c q : ℝ) : ℕ → ℝ
  | 0 => a + b + c - a * b * c
  | k + 1 => (a + b + c) * q ^ (k + 1) +
      a * b * c * q ^ k * (1 - q ^ (k + 1) - q ^ (k + 2))

private noncomputable def cdhFactor (a b c q : ℝ) (n : ℕ) : ℝ :=
  (1 - a * b * q ^ n) * (1 - a * c * q ^ n) * (1 - b * c * q ^ n)

/-- The recurrence and initial values in (1.5). -/
private noncomputable def continuousDualHahn (a b c q x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * x - cdhDiagonal a b c q 0
  | k + 2 => (2 * x - cdhDiagonal a b c q (k + 1)) * continuousDualHahn a b c q x (k + 1) -
      cdhFactor a b c q k * (1 - q ^ (k + 1)) * continuousDualHahn a b c q x k

private noncomputable def connectionDenominator (a b c d q : ℝ) (n i : ℕ) : ℝ :=
  pochhammer (a * b * c * d * q ^ ((n : ℤ) + (i : ℤ) - 1)) q (n - i)

/-- The normalization of the Askey–Wilson polynomials in (1.6). -/
private noncomputable def askeyWilson (a b c d q x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    qBinomial q n i * (-a) ^ (n - i) * q ^ ((n - i).choose 2) *
      (pochhammer (b * c * q ^ i) q (n - i) * pochhammer (b * d * q ^ i) q (n - i) *
        pochhammer (c * d * q ^ i) q (n - i) / connectionDenominator a b c d q n i) *
      continuousDualHahn b c d q x i

private noncomputable def cdhSeriesTerm (a b c q x t : ℝ) (i : ℕ) : ℝ :=
  t ^ i / pochhammer q q i * continuousDualHahn a b c q x i

private noncomputable def cdhGenerating (a b c q x t : ℝ) : ℝ :=
  ∑' i : ℕ, cdhSeriesTerm a b c q x t i

/-- Remark 3 supplies the difference quotient and the power-series value at zero. -/
private noncomputable def cdhJacksonIterate (a b c q x : ℝ) : ℕ → ℝ → ℝ
  | 0 => cdhGenerating a b c q x
  | k + 1 => fun t =>
      if t = 0 then continuousDualHahn a b c q x (k + 1) / (1 - q) ^ (k + 1)
      else (cdhJacksonIterate a b c q x k (q * t) - cdhJacksonIterate a b c q x k t) /
        (t * (q - 1))

private noncomputable def conjectureDenominator (a b c q t : ℝ) (n : ℕ) : ℝ :=
  pochhammer (a * t) q n * pochhammer (b * t) q n * pochhammer (c * t) q n

/-- Conjecture 1 in the author's arXiv v2, with its printed power of `1 - q`. -/
def wishpool_target_prop : Prop :=
  ∀ (a b c q x t : ℝ) (n : ℕ),
    -1 < q → q < 1 → |x| ≤ 1 → |t| < 1 →
    conjectureDenominator a b c q t n ≠ 0 →
    (∀ i ≤ n, connectionDenominator a b c t q n i ≠ 0) →
    (∀ j ≤ n, Summable (cdhSeriesTerm a b c q x (q ^ j * t))) →
    cdhJacksonIterate a b c q x n t =
      (1 - q) ^ n * askeyWilson a b c t q x n / conjectureDenominator a b c q t n *
        cdhGenerating a b c q x t

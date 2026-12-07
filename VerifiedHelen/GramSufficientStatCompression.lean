import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Helen (Zheng, Popa, Gonzalez, Stoica, S&P 2019) compresses each party's
local least-squares data to a Gram sufficient statistic.

A raw table of `N` rows and `d` features stores `N * d` feature entries plus
`N` labels. The Gram summary stores the `d * d` matrix `XᵀX` and the `d`
vector `Xᵀy`, so its size depends only on `d`.
-/

namespace VerifiedHelen.GramSufficientStatCompression

/-- Feature entries plus one label per row. -/
def rawEntryCount (N d : ℕ) : ℕ :=
  N * d + N

/-- Entries in `XᵀX` (`d * d`) together with entries in `Xᵀy` (`d`). -/
def gramSummaryCount (d : ℕ) : ℕ :=
  d * d + d

theorem gram_summary_strictly_smaller_when_samples_exceed_features
    {N d : ℕ} (hd : 1 ≤ d) (hNd : d < N) :
    gramSummaryCount d < rawEntryCount N d := by
  unfold gramSummaryCount rawEntryCount
  nlinarith

/-- `2,550 * 1,900 = 4,845,000` Gram-scaled entries against `5,100,000` raw entries. -/
theorem concrete_100k_rows_50_features_compression :
    gramSummaryCount 50 * 1900 < rawEntryCount 100000 50 := by
  unfold gramSummaryCount rawEntryCount
  decide

theorem gram_summary_independent_of_sample_size (d N1 N2 : ℕ) :
    (fun (_N : ℕ) => gramSummaryCount d) N1 =
      (fun (_N : ℕ) => gramSummaryCount d) N2 :=
  rfl

/-- Right-multiplication passes through a finite sum (`Finset.sum_mul` for a commutative ring). -/
private theorem sum_mul {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (a : R) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons j s hj ih =>
    simp only [Finset.sum_cons hj, add_mul, ih]

theorem local_least_squares_gradient_via_gram_identity
    {R : Type*} [CommRing R] {ι : Type*} (rows : Finset ι) (x y : ι → R) (w : R) :
    (∑ i ∈ rows, x i * (x i * w - y i)) =
      (∑ i ∈ rows, x i * x i) * w - (∑ i ∈ rows, x i * y i) := by
  have hterm : ∀ i, x i * (x i * w - y i) = x i * x i * w - x i * y i := by
    intro i
    rw [mul_sub, ← mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← sum_mul]

theorem multi_party_gram_sum_equals_pooled_dataset_gram (A1 A2 b1 b2 w : ℤ) :
    (A1 + A2) * w - (b1 + b2) = (A1 * w - b1) + (A2 * w - b2) := by
  ring

end VerifiedHelen.GramSufficientStatCompression

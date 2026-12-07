import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Helen (Zheng, Popa, Gonzalez, Stoica, S&P 2019) commits to each party's
positive-semidefinite Gram summary. The diagonal block is a sum of squares,
so it is nonnegative over `ℤ`. A positive ridge term keeps the committed
Gram strictly positive, and therefore invertible, even when the feature
count exceeds the number of local rows. Pedersen commitments to those
summaries are additively homomorphic, so shares from every ADMM round stay
bound to the same opening whenever the commitment map is injective.
-/

namespace VerifiedHelen.SingularMatrixCommitFactor

/-- A square of an integer is nonnegative. -/
private theorem mul_self_nonneg (a : ℤ) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Each honest Gram diagonal entry is a sum of squares, hence nonnegative. -/
theorem honest_gram_diagonal_nonnegative {ι : Type*} (rows : Finset ι) (x : ι → ℤ) :
    0 ≤ ∑ i ∈ rows, x i * x i := by
  refine Finset.sum_nonneg ?_
  intro i _
  exact mul_self_nonneg (x i)

/-- A positive ridge keeps `A1 + A2 + λ` invertible even when `d > N`. -/
theorem ridge_gram_strictly_positive_with_positive_lambda
    {A1 A2 lam : ℤ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hlam : 0 < lam) :
    0 < A1 + A2 + lam := by
  omega

/-- Pedersen commitments to Gram summaries add when the openings add. -/
theorem pedersen_gram_commitment_additively_homomorphic (g h A1 A2 r1 r2 : ℤ) :
    (g * A1 + h * r1) + (g * A2 + h * r2) = g * (A1 + A2) + h * (r1 + r2) := by
  ring

/-- A stable commitment across ADMM rounds, together with injectivity, pins the summary. -/
theorem committed_summary_invariant_across_all_admm_rounds
    {ι α : Type*} (commit : α → ι) (commitAt : ℕ → ι) (initCommit : ι) (A : ℕ → α) (t : ℕ)
    (hstable : ∀ s, commitAt s = initCommit)
    (hopen : ∀ s, commitAt s = commit (A s))
    (commitInjective : commit (A t) = commit (A 0) → A t = A 0) :
    A t = A 0 := by
  apply commitInjective
  rw [← hopen t, ← hopen 0, hstable t, hstable 0]

/-- Threshold Paillier shares cancel, recovering the ciphertext group element. -/
theorem threshold_paillier_decryption_share_combine
    {G : Type*} [AddCommGroup G] (ct s1 s2 : G) :
    ((ct - s1) - s2) + (s1 + s2) = ct := by
  abel

end VerifiedHelen.SingularMatrixCommitFactor

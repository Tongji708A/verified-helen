import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Helen (Zheng, Popa, Gonzalez, Stoica, S&P 2019) commits each party to a
positive-semidefinite Gram summary before ADMM. These statements record what
fails when that commitment is skipped: a last-round change of the linear term
moves the pooled ridge weight by a chosen integer, a non-PSD Gram makes the
ridge Hessian singular, the raw-data MPC payload is larger than Helen's
summary, and a nonzero Pedersen base rejects a changed opening.
-/

namespace VerifiedHelen.HelenSoundnessExtractor

/-- An uncommitted last-round change `b2 ↦ b2 + H * delta` moves the ridge weight by `delta`. -/
theorem uncommitted_mid_training_rhs_drift_skews_global_optimum
    (A1 A2 lam b1 b2 z_hon delta H b2' z_bad : ℤ)
    (hH : H = A1 + A2 + lam)
    (hb2' : b2' = b2 + H * delta)
    (hz : z_bad = z_hon + delta)
    (hhon : H * z_hon = b1 + b2)
    (hpos : 0 < H)
    (hdelta : delta ≠ 0) :
    H * z_bad = b1 + b2' ∧ z_bad ≠ z_hon ∧ H ≠ 0 := by
  constructor
  · rw [hz, hb2', hH]
    calc
      (A1 + A2 + lam) * (z_hon + delta) =
          (A1 + A2 + lam) * z_hon + (A1 + A2 + lam) * delta := by ring
      _ = b1 + b2 + (A1 + A2 + lam) * delta := by
        have hhon' : (A1 + A2 + lam) * z_hon = b1 + b2 := by
          simpa [hH] using hhon
        rw [hhon']
      _ = b1 + (b2 + (A1 + A2 + lam) * delta) := by ring
  constructor
  · rw [hz]
    omega
  · omega

/-- A rogue non-PSD block `A2 = -(A1 + lam)` makes the pooled ridge Hessian singular. -/
theorem negative_rogue_gram_matrix_breaks_ridge_invertibility
    (A1 A2 lam : ℤ) (hA2 : A2 = -(A1 + lam)) :
    A1 + A2 + lam = 0 := by
  omega

/-- Helen's Gram-plus-linear summary is smaller than shipping the raw sample matrix. -/
theorem raw_data_mpc_exceeds_helen_summary_cost (N d : ℕ) (hN : N = 50000) (hd : d = 20) :
    d * d + d < N * d := by
  subst hN
  subst hd
  decide

/-- A Pedersen commitment with nonzero base `g` rejects a mid-training change of `b2`. -/
theorem binding_commitment_rejects_mid_training_drift
    (g h r b2 b2' : ℤ) (hg : g ≠ 0) (hb : b2' ≠ b2) :
    g * b2' + h * r ≠ g * b2 + h * r := by
  intro h_eq
  apply hb
  apply mul_left_cancel₀ hg
  have hdiff : g * b2' + h * r - (h * r) = g * b2 + h * r - (h * r) := by
    linarith
  simpa [add_sub_cancel_right] using hdiff

end VerifiedHelen.HelenSoundnessExtractor

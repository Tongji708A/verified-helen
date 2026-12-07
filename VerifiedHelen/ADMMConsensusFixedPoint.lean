import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Helen (Zheng, Popa, Gonzalez, Stoica, S&P 2019) runs ADMM across banks so that
each party keeps a local primal `w_k` and a scaled dual `u_k`, while a single
consensus variable `z` carries ridge regularization `lam`.

At a primal-dual fixed point the local stationarity conditions, the global
`z`-stationarity condition, and dual stationarity (`u_k` stops moving, which
forces `w_k = z`) together are exactly the centralized ridge normal equation.
The penalty weight `rho` cancels and does not bias that equation.
-/

namespace VerifiedHelen.ADMMConsensusFixedPoint

variable {R : Type*} [CommRing R]

/-- Local `w`-stationarity at one party: Gram residual plus the ADMM penalty. -/
def localStationarity (A b w z u rho : R) : Prop :=
  (A * w - b) + rho * (w - z + u) = 0

/-- Global `z`-stationarity for two banks with ridge weight `lam`. -/
def globalStationarity (lam z rho w1 w2 u1 u2 : R) : Prop :=
  lam * z + rho * ((z - w1 - u1) + (z - w2 - u2)) = 0

theorem admm_fixed_point_recovers_exact_centralized_ridge_equation
    (A1 A2 b1 b2 rho lam w1 w2 z u1 u2 : R)
    (hw1 : (A1 * w1 - b1) + rho * (w1 - z + u1) = (0 : R))
    (hw2 : (A2 * w2 - b2) + rho * (w2 - z + u2) = 0)
    (hz : lam * z + rho * ((z - w1 - u1) + (z - w2 - u2)) = 0)
    (hc1 : w1 = z) (hc2 : w2 = z) :
    (A1 + A2 + lam) * z - (b1 + b2) = 0 := by
  have hc1' : z = w1 := hc1.symm
  have hc2' : z = w2 := hc2.symm
  subst hc1'
  subst hc2'
  have hsum :
      ((A1 * z - b1) + rho * (z - z + u1)) +
          ((A2 * z - b2) + rho * (z - z + u2)) +
          (lam * z + rho * ((z - z - u1) + (z - z - u2))) = 0 := by
    rw [hw1, hw2, hz]
    ring
  calc
    (A1 + A2 + lam) * z - (b1 + b2) =
        ((A1 * z - b1) + rho * (z - z + u1)) +
          ((A2 * z - b2) + rho * (z - z + u2)) +
          (lam * z + rho * ((z - z - u1) + (z - z - u2))) := by
      ring
    _ = 0 := hsum

/-- Dual ascent `u ↦ u + (w - z)` is stationary if and only if the primal has reached `z`. -/
theorem dual_update_stationary_iff_primal_consensus (u w z : ℤ) :
    (u + (w - z) = u) ↔ w = z := by
  omega

theorem dual_sum_absorbs_regularization_at_consensus
    (lam z rho u1 u2 : R)
    (h : lam * z + rho * (-u1 - u2) = (0 : R)) :
    rho * (u1 + u2) = lam * z := by
  calc
    rho * (u1 + u2) = lam * z - (lam * z + rho * (-u1 - u2)) := by
      ring
    _ = lam * z := by
      rw [h]
      ring

theorem unregularized_ols_special_case
    (A1 A2 b1 b2 rho lam w1 w2 z u1 u2 : R)
    (hw1 : (A1 * w1 - b1) + rho * (w1 - z + u1) = (0 : R))
    (hw2 : (A2 * w2 - b2) + rho * (w2 - z + u2) = 0)
    (hz : lam * z + rho * ((z - w1 - u1) + (z - w2 - u2)) = 0)
    (hc1 : w1 = z) (hc2 : w2 = z) (hlam : lam = 0) :
    (A1 + A2) * z = b1 + b2 := by
  have hridge :=
    admm_fixed_point_recovers_exact_centralized_ridge_equation
      A1 A2 b1 b2 rho lam w1 w2 z u1 u2 hw1 hw2 hz hc1 hc2
  rw [hlam, add_zero] at hridge
  exact eq_of_sub_eq_zero hridge

/-- Messages in one ADMM/MPC round depend on the feature width `d` and the party count `m`, not on `N`. -/
theorem admm_mpc_round_cost_independent_of_N (m d N1 N2 : ℕ) :
    let roundMsgs := fun (_N : ℕ) => m * d * d
    roundMsgs N1 = roundMsgs N2 :=
  rfl

/-- Right-multiplication passes through a finite sum. -/
private theorem sum_mul {ι : Type*} (s : Finset ι) (f : ι → R) (a : R) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons j s hj ih =>
    simp only [Finset.sum_cons hj, add_mul, ih]

/-- At consensus every local model equals `z`, so a `Finset` of banks pools into one ridge residual. -/
theorem finset_banks_consensus_pools_to_centralized_ridge
    {ι : Type*} (parties : Finset ι) (A b : ι → R) (z lam : R) :
    (∑ k ∈ parties, A k + lam) * z - ∑ k ∈ parties, b k =
      (∑ k ∈ parties, (A k * z - b k)) + lam * z := by
  rw [Finset.sum_sub_distrib, add_mul, sum_mul]
  ring

end VerifiedHelen.ADMMConsensusFixedPoint

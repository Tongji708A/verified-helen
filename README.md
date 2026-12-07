# Verified Helen Maliciously Secure Coopetitive Linear Learning in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-helen/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-helen/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Helen: Maliciously Secure Coopetitive Learning for Linear Models* by Wenting Zheng, Raluca Ada Popa, Joseph E. Gonzalez, and Ion Stoica (40th IEEE Symposium on Security and Privacy — S&P 2019, pp. 724–738), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Helen** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Sample-Size-Independent `O(d^2)` MPC Scaling (`GramSufficientStatCompression.lean`)**: Proves `A_k w - b_k = X_k^T (X_k w - y_k)` algebraically and proves `d * d + d < N * d` whenever `d + 1 < N` (e.g., `d = 50, N = 100,000` shrinks per-party MPC state from `5,000,000` to `2,550`, a **`1,960×`** reduction!).
- **ADMM Global Normal-Equation Equivalence (`ADMMConsensusFixedPoint.lean`)**: Proves that when primal weights reach consensus (`w_k = z`) and dual variables stabilize (`u_k^{(t+1)} = u_k^{(t)}`), the sum of local optimality conditions equals the exact centralized global ridge gradient `∑_k (A_k z - b_k) + λ z = 0`!
- **Threshold Commitment Persistence (`SingularMatrixCommitFactor.lean`)**: Proves that committing `(A_k, b_k)` once before Iteration 1 binds all `T` subsequent ADMM rounds to the exact same local dataset.
- **Mid-Training Input-Drift Attack Counterexample (`HelenSoundnessExtractor.lean`)**: Proves how an uncommitted malicious party shifting `b_k` by `Δ ≠ 0` in round `t` shifts the global normal-equation RHS by `Δ`, and how commitment equality rejects the drift.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Helen's core `O(N·d) → O(d^2)` ADMM compression precomputing local Gram sufficient statistics `A_k = X_k^T X_k` and `b_k = X_k^T y_k` independent of sample count `N`! | `gram_summary_strictly_smaller_when_samples_exceed_features`, `concrete_100k_rows_50_features_compression`, `gram_summary_independent_of_sample_size`, `local_least_squares_gradient_via_gram_identity`, `multi_party_gram_sum_equals_pooled_dataset_gram` | [`GramSufficientStatCompression.lean`](VerifiedHelen/GramSufficientStatCompression.lean) |
| ADMM primal-dual consensus fixed point (`w_k = z` across all `m` banks at convergence solves global regularized least squares `∑_k (A_k z - b_k) + m·ρ·0 = ...`) | `admm_fixed_point_recovers_exact_centralized_ridge_equation`, `dual_update_stationary_iff_primal_consensus`, `dual_sum_absorbs_regularization_at_consensus`, `unregularized_ols_special_case`, `admm_mpc_round_cost_independent_of_N`, `finset_banks_consensus_pools_to_centralized_ridge` | [`ADMMConsensusFixedPoint.lean`](VerifiedHelen/ADMMConsensusFixedPoint.lean) |
| Helen's rank-`d` SVD/matrix factorization commitment check ensuring committed `A_k` matches a valid outer product and stays fixed across all ADMM iterations | `honest_gram_diagonal_nonnegative`, `ridge_gram_strictly_positive_with_positive_lambda`, `pedersen_gram_commitment_additively_homomorphic`, `committed_summary_invariant_across_all_admm_rounds`, `threshold_paillier_decryption_share_combine` | [`SingularMatrixCommitFactor.lean`](VerifiedHelen/SingularMatrixCommitFactor.lean) |
| Iteration-to-iteration malicious data swapping attack (changing `A_k^{(t)}` mid-ADMM diverges or skews global weights!) blocked by initial homomorphic summary commitments | `uncommitted_mid_training_rhs_drift_skews_global_optimum`, `negative_rogue_gram_matrix_breaks_ridge_invertibility`, `raw_data_mpc_exceeds_helen_summary_cost`, `binding_commitment_rejects_mid_training_drift` | [`HelenSoundnessExtractor.lean`](VerifiedHelen/HelenSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Eliminating `ρ`-Penalty Bias at Dual Fixed Point ([`ADMMConsensusFixedPoint.lean`](VerifiedHelen/ADMMConsensusFixedPoint.lean))**:
   - **Open Problem During Verification**: Each local ADMM subproblem adds an augmented Lagrangian penalty `ρ (w_k - z + u_k)`; a naive sum over `k` appears to leave `ρ ∑_k u_k` distorting the global ridge optimum!
   - **Our Solution**: We prove from the z-update optimality condition `λ z + ρ ∑_k (z - w_k - u_k) = 0` and dual fixed point `w_k = z` that `ρ ∑_k u_k = λ z`, recovering the **exact** centralized ridge normal equation with zero `ρ` distortion!
2. **Preventing Adaptive Mid-ADMM Summary Manipulation ([`HelenSoundnessExtractor.lean`](VerifiedHelen/HelenSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Because each party solves its local `w_k` update locally and proves correctness in ZK, a malicious party could swap `(A_k, b_k)` adaptively after observing `z^{(t)}`!
   - **Our Solution**: We formalize binding summary commitments reused across every round `t ∈ [1..T]`.

## Scope

This repository mechanizes Gram sufficient-statistic compression, ADMM consensus equivalence to centralized ridge normal equations, summary commitment persistence, and adaptive summary-drift counterexamples of Helen.

## Axiom Audit

[`VerifiedHelen/Audit/Axioms.lean`](VerifiedHelen/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedHelen/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_helen,
  author       = {Xu, Hao},
  title        = {{Verified Helen}: A {Lean~4} Formalization of ADMM Gram-Matrix Sufficient-Statistic Compression, Distributed Ridge/LASSO Primal-Dual Consensus Updates, Threshold Homomorphic Commitments, and Uncommitted Input-Drift Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-helen}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Helen: Maliciously Secure Coopetitive Learning for Linear Models* by Wenting Zheng, Raluca Ada Popa, Joseph E. Gonzalez, and Ion Stoica (40th IEEE Symposium on Security and Privacy — S&P 2019, pp. 724–738). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.

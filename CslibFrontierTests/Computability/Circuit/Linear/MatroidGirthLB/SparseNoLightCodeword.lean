/-
Copyright (c) 2026 Daniel M. Borkhus and Liyang1145. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus, Liyang1145
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.SparseNoLightCodeword

/-! Boundary and nonvacuity checks for the sparse Bernoulli matrix probability bound. -/

open Cslib.Circuits.Linear.MatroidGirthLB

/-- The explicit probability bound is less than one at these sparse parameters, so a matrix
satisfying the lower bound actually exists. -/
example : ∃ A : Matrix (Fin 256) (Fin 3) (ZMod 2), NoLightCodeword A 64 := by
  classical
  let D := bernoulliMatrixDist 256 3 (1 / 4) (by norm_num) (by norm_num)
  have hlog : Real.log (3 : ℝ) ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)]
  have hN : 32 * Real.log (↑(3 : ℕ)) ≤ (↑(256 : ℕ) : ℝ) * (1 / 4) := by
    push_cast
    linarith
  have hbound : D.prob (fun A => ¬ NoLightCodeword A 64) ≤
      2 / (3 : ℝ) + Real.exp (-(3 : ℝ) / 2) := by
    have h := bernoulliMatrixDist_prob_not_noLightCodeword (Q := 256) (n := 3)
      (p := 1 / 4) (by norm_num) (by norm_num) (by decide) hN
    norm_num at h ⊢
    exact h
  have hsmall : Real.exp (-(3 : ℝ) / 2) < 1 / 3 := by
    rw [show -(3 : ℝ) / 2 = -(3 / 2) by ring, Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ (Real.exp_pos _)).2
    have h := Real.quadratic_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num)
    linarith
  by_contra! h
  have ht : D.prob (fun A => ¬ NoLightCodeword A 64) = 1 :=
    (D.prob_congr fun A => iff_true_intro (h A)).trans D.prob_true
  linarith

/-- At zero input dimension the condition is vacuous, even with no rows. -/
example (A : Matrix (Fin 0) (Fin 0) (ZMod 2)) : NoLightCodeword A 0 := by
  intro b hb
  exact (hb (Subsingleton.elim _ _)).elim

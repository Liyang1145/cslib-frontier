/-
Copyright (c) 2026 Daniel M. Borkhus and Liyang1145. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus, Liyang1145
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.HalfShareDesign

/-! Ordinary-import checks for the deterministic witness and necessary capacity. -/

open Cslib.Combinatorics

-- The last block of size two is shifted to fit rather than shortened.
example : halfShareBlock (n := 5) (m := 2) (by decide) 2 = {3, 4} := by decide

-- For these three concrete blocks, check every nonempty subset of the five points.
example : ∀ A : Finset (Fin 5), A.Nonempty →
    ∃ i : Fin 3, A.card * 2 ≤
      2 * 5 * (halfShareBlock (n := 5) (m := 2) (by decide) i.val ∩ A).card := by decide

-- Two blocks of size two cannot cover five singleton targets.
example : ¬ HalfShareDesign 5 2 2 := by
  intro h
  exact (by decide : ¬ 5 ≤ 2 * 2) ((halfShareDesign_iff (by decide) (by decide)).1 h)

-- Equality in the capacity criterion is allowed.
example : HalfShareDesign 6 3 2 := (halfShareDesign_iff (by decide) (by decide)).2 (by decide)

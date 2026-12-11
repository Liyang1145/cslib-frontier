/-
Copyright (c) 2026 Daniel M. Borkhus and Liyang1145. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus, Liyang1145
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.BernoulliMatrix
import CslibFrontier.Foundations.Data.Code.HammingBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Light codeword probabilities for sparse Bernoulli matrices

A sparse random binary matrix should map each nonzero vector to a word whose weight depends on
the weight of the input. The two ranges are separated at `p * wt(b) = 1 / 2`. The existing
Bernoulli matrix tail bound then gives a decaying bound for either range. Summation by input
weight in the small range and a union bound over all vectors in the large range bound the
probability of any nonzero input producing a light word.

This formalizes the finite probabilistic S2 claim proposed in CSLib Frontier issue #13414. It
does not assert a circuit lower bound.
-/

public section

namespace Cslib.Circuits.Linear.MatroidGirthLB

open Cslib.Probability (FinDist)

private theorem exp_neg_two_mul_le_sparse {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have he : 1 + 2 * x ≤ Real.exp (2 * x) := by
    simpa only [add_comm] using Real.add_one_le_exp (2 * x)
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have hn : 0 ≤ 1 - x := by linarith
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  exact hprod.trans (mul_le_mul_of_nonneg_left he hn)

private theorem exp_neg_two_mul_le_half {x : ℝ} (hx : 1 / 2 ≤ x) :
    Real.exp (-2 * x) ≤ 1 / 2 := by
  have he : 1 + 2 * x ≤ Real.exp (2 * x) := by
    simpa only [add_comm] using Real.add_one_le_exp (2 * x)
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, ← one_div]
  exact (div_le_div_iff_of_pos_left (by norm_num) (Real.exp_pos _) (by norm_num)).2 (by linarith)

/-- A single input vector is unlikely to map to a word lighter than either its weight-dependent
threshold or one eighth of the output length. -/
theorem bernoulliMatrixDist_prob_lt_min_weight {Q n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hphalf : p ≤ 1 / 2) (b : Fin n → ZMod 2) :
    (bernoulliMatrixDist Q n p hp (by linarith)).prob
        (fun A => (hammingWeight (A.mulVec b) : ℝ) <
          min ((Q : ℝ) * (p * hammingWeight b) / 4) ((Q : ℝ) / 8)) ≤
      if p * hammingWeight b ≤ 1 / 2
      then Real.exp (-(Q : ℝ) * (p * hammingWeight b) / 16)
      else Real.exp (-(Q : ℝ) / 32) := by
  let x : ℝ := p * hammingWeight b
  let a : ℝ := min ((Q : ℝ) * x / 4) ((Q : ℝ) / 8)
  let q : ℝ := (1 - (1 - 2 * p) ^ hammingWeight b) / 2
  let D := bernoulliMatrixDist Q n p hp (by linarith : p ≤ 1)
  change D.prob (fun A => (hammingWeight (A.mulVec b) : ℝ) < a) ≤
    if x ≤ 1 / 2 then Real.exp (-(Q : ℝ) * x / 16) else Real.exp (-(Q : ℝ) / 32)
  have htail : D.prob (fun A => (hammingWeight (A.mulVec b) : ℝ) ≤ a) ≤
      Real.exp (a * Real.log 2 - (Q : ℝ) * q / 2) := by
    simpa only [D, q, add_zero] using
      (bernoulliMatrixDist_prob_weight_le (m := Q) hp hphalf b 0 a)
  refine (D.prob_mono (fun _ h => h.le)).trans (htail.trans ?_)
  have hx : 0 ≤ x := mul_nonneg hp (Nat.cast_nonneg _)
  have ha : 0 ≤ a := le_min (by positivity) (by positivity)
  have hQ : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hlog : Real.log 2 ≤ 3 / 4 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hlogmul := mul_le_mul_of_nonneg_left hlog ha
  have hbias : (1 - 2 * p) ^ hammingWeight b ≤ Real.exp (-2 * x) := by
    simpa only [x, mul_assoc] using one_sub_two_mul_pow_le_exp hphalf (hammingWeight b)
  split_ifs with hhalf
  · have hq : x / 2 ≤ q := by
      dsimp only [q]
      linarith [hbias.trans (exp_neg_two_mul_le_sparse hx hhalf)]
    have hQq := mul_le_mul_of_nonneg_left hq hQ
    have ha_le : a ≤ (Q : ℝ) * x / 4 := min_le_left _ _
    exact Real.exp_le_exp.mpr (by linarith)
  · have hq : 1 / 4 ≤ q := by
      dsimp only [q]
      linarith [hbias.trans (exp_neg_two_mul_le_half (le_of_lt (not_le.mp hhalf)))]
    have hQq := mul_le_mul_of_nonneg_left hq hQ
    have ha_le : a ≤ (Q : ℝ) / 8 := min_le_right _ _
    exact Real.exp_le_exp.mpr (by linarith)


open scoped BigOperators
open Finset

private theorem weight_sphere_card (n w : ℕ) :
    ((univ : Finset (Fin n → ZMod 2)).filter (fun b => hammingWeight b = w)).card =
      n.choose w := by
  simpa only [hammingWeight_eq_hammingNorm, hammingDist_zero_left, Fintype.card_fin,
    show (2 : ℕ) - 1 = 1 by decide, one_pow, mul_one] using
    (Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow (ι := Fin n)
      (β := fun _ => ZMod 2) (q := 2) (fun _ => ZMod.card 2) (0 : Fin n → ZMod 2) w)

private theorem weight_le_length {n : ℕ} (b : Fin n → ZMod 2) :
    hammingWeight b ≤ n := by
  calc
    hammingWeight b ≤ Fintype.card (Fin n) := by
      rw [hammingWeight_eq_card_filter, ← card_univ]
      exact card_filter_le _ _
    _ = n := Fintype.card_fin n

private theorem weight_pos_of_ne_zero {n : ℕ} {b : Fin n → ZMod 2} (hb : b ≠ 0) :
    0 < hammingWeight b := Nat.pos_of_ne_zero (by
  rwa [hammingWeight_eq_hammingNorm, ne_eq, hammingNorm_eq_zero])

private theorem exp_lt_weight_small_bound {n w : ℕ} (hn : 2 ≤ n) {N : ℝ}
    (hN : 32 * Real.log n ≤ N) :
    Real.exp (-N * w / 16) ≤ ((n : ℝ)⁻¹) ^ (2 * w) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
  calc
    Real.exp (-N * w / 16) ≤ Real.exp ((↑(2 * w) : ℝ) * (-Real.log n)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    _ = ((n : ℝ)⁻¹) ^ (2 * w) := by
      rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log hnpos]

private theorem sum_nonzero_inv_pow_weight_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ b ∈ (univ : Finset (Fin n → ZMod 2)).filter (· ≠ 0),
      ((n : ℝ)⁻¹) ^ (2 * hammingWeight b)) ≤ 2 / (n : ℝ) := by
  classical
  let s := (univ : Finset (Fin n → ZMod 2)).filter (· ≠ 0)
  let r : ℝ := (n : ℝ)⁻¹
  let w : (Fin n → ZMod 2) → ℕ := hammingWeight
  have hr0 : 0 ≤ r := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnz : (n : ℝ) ≠ 0 := by linarith
  have hrhalf : r ≤ 1 / 2 := by
    simpa only [r, one_div] using (inv_le_inv₀ (by linarith) (by norm_num)).2 hnr
  have hmaps : (s : Set (Fin n → ZMod 2)).MapsTo (fun b => w b - 1) (range n) := by
    intro b hb
    have hb' : b ≠ 0 := (mem_filter.1 hb).2
    exact mem_range.2 (by
      have hp := weight_pos_of_ne_zero hb'
      have hwle := weight_le_length b
      dsimp only [w]
      omega)
  change (∑ b ∈ s, r ^ (2 * w b)) ≤ _
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    (∑ j ∈ range n, ∑ b ∈ s.filter (fun b => w b - 1 = j), r ^ (2 * w b)) ≤
        ∑ j ∈ range n, r ^ (j + 1) := by
      refine sum_le_sum fun j _ => ?_
      let fiber := s.filter (fun b => w b - 1 = j)
      have hfiber (b) (hb : b ∈ fiber) : w b = j + 1 := by
        obtain ⟨hb₁, hb₂⟩ := mem_filter.1 hb
        have hp := weight_pos_of_ne_zero (mem_filter.1 hb₁).2
        dsimp only [w] at hb₂ ⊢
        omega
      have hcard : fiber.card ≤ n ^ (j + 1) := by
        have hsub : fiber ⊆ (univ : Finset (Fin n → ZMod 2)).filter
            (fun b => hammingWeight b = j + 1) :=
          fun b hb => mem_filter.2 ⟨mem_univ _, hfiber b hb⟩
        exact (card_le_card hsub).trans (by rw [weight_sphere_card]; exact Nat.choose_le_pow _ _)
      calc (∑ b ∈ fiber, r ^ (2 * w b)) = (fiber.card : ℝ) * r ^ (2 * (j + 1)) := by
              rw [sum_congr rfl (fun b hb => by rw [hfiber b hb]), sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ (j + 1) * r ^ (2 * (j + 1)) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hr0 _)
        _ = r ^ (j + 1) := by
              rw [show 2 * (j + 1) = (j + 1) + (j + 1) by omega, pow_add r,
                ← mul_assoc, ← mul_pow, show (n : ℝ) * r = 1 from mul_inv_cancel₀ hnz,
                one_pow, one_mul]
    _ ≤ ∑ j ∈ range n, r * (1 / (2 : ℝ)) ^ j := by
      refine sum_le_sum fun j _ => ?_
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrhalf _) hr0
    _ ≤ 2 / (n : ℝ) := by
      rw [← mul_sum]
      calc
        r * (∑ j ∈ range n, (1 / (2 : ℝ)) ^ j) ≤ r * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hr0
        _ = 2 / (n : ℝ) := by simp only [r, div_eq_mul_inv, mul_comm]

/-- No nonzero input vector maps to a word below its weight-dependent lower threshold. -/
@[expose] def NoLightCodeword {Q n : ℕ} (A : Matrix (Fin Q) (Fin n) (ZMod 2)) (N : ℝ) : Prop :=
  ∀ b : Fin n → ZMod 2, b ≠ 0 →
    min (N * hammingWeight b / 4) ((Q : ℝ) / 8) ≤ (hammingWeight (A.mulVec b) : ℝ)

/-- For sufficiently many rows and sufficiently large expected column weight, failure of
`NoLightCodeword` has probability at most `2/n + exp(-n/2)`. -/
theorem bernoulliMatrixDist_prob_not_noLightCodeword {Q n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hphalf : p ≤ 1 / 2) (hQ : 40 * n ≤ Q) (hN : 32 * Real.log n ≤ (Q : ℝ) * p) :
    (bernoulliMatrixDist Q n p hp (by linarith)).prob
        (fun A => ¬ NoLightCodeword A ((Q : ℝ) * p)) ≤
      2 / (n : ℝ) + Real.exp (-(n : ℝ) / 2) := by
  classical
  let D := bernoulliMatrixDist Q n p hp (by linarith : p ≤ 1)
  change D.prob (fun A => ¬ NoLightCodeword A ((Q : ℝ) * p)) ≤ _
  by_cases hn : 2 ≤ n
  · let s := (univ : Finset (Fin n → ZMod 2)).filter (· ≠ 0)
    let r : ℝ := (n : ℝ)⁻¹
    let E := Real.exp (-(Q : ℝ) / 32)
    let P (b : Fin n → ZMod 2) (A : Matrix (Fin Q) (Fin n) (ZMod 2)) :=
      (hammingWeight (A.mulVec b) : ℝ) <
        min ((Q : ℝ) * (p * hammingWeight b) / 4) ((Q : ℝ) / 8)
    have hfail : D.prob (fun A => ¬ NoLightCodeword A ((Q : ℝ) * p)) =
        D.prob (fun A => ∃ b ∈ s, P b A) := by
      apply D.prob_congr
      intro A
      simp only [NoLightCodeword, not_forall, not_le, exists_prop, s, mem_filter, mem_univ,
        true_and, P, mul_assoc]
    have hE : (2 : ℝ) ^ n * E ≤ Real.exp (-(n : ℝ) / 2) := by
      have hlog : Real.log 2 ≤ 3 / 4 := Real.log_two_lt_d9.le.trans (by norm_num)
      have hlogn := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have hQr : 40 * (n : ℝ) ≤ Q := by exact_mod_cast hQ
      have he : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      rw [he]
      dsimp only [E]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [hfail]
    refine (D.prob_exists_finset_le s P).trans ?_
    calc
      (∑ b ∈ s, D.prob (P b)) ≤ ∑ b ∈ s, (r ^ (2 * hammingWeight b) + E) := by
        refine sum_le_sum fun b _ => ?_
        refine (bernoulliMatrixDist_prob_lt_min_weight (Q := Q) hp hphalf b).trans ?_
        split_ifs
        · rw [show -(Q : ℝ) * (p * hammingWeight b) = -((Q : ℝ) * p) * hammingWeight b
            by ring]
          exact (exp_lt_weight_small_bound hn hN).trans
            (le_add_of_nonneg_right (Real.exp_pos _).le)
        · exact le_add_of_nonneg_left (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) _)
      _ ≤ 2 / (n : ℝ) + Real.exp (-(n : ℝ) / 2) := by
        rw [sum_add_distrib]
        refine add_le_add (sum_nonzero_inv_pow_weight_le hn) ?_
        calc
          (∑ _ ∈ s, E) ≤ ∑ _ : Fin n → ZMod 2, E :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
          _ = (2 : ℝ) ^ n * E := by
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
            norm_cast
          _ ≤ _ := hE
  · refine (D.prob_le_one _).trans ?_
    interval_cases n
    · norm_num
    · norm_num
      linarith [Real.exp_pos (-(1 : ℝ) / 2)]


/-- The mass of a matrix under the independent Bernoulli distribution is the product of
its entry masses. -/
theorem bernoulliMatrixDist_pmf_eq_prod {Q n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Matrix (Fin Q) (Fin n) (ZMod 2)) :
    (bernoulliMatrixDist Q n p hp hp1).pmf A =
      ∏ i, ∏ j, if A i j = 0 then 1 - p else p := by
  change
    (FinDist.pi (fun _ : Fin Q => bernoulliVecDist n p hp hp1)).pmf
      (fun i : Fin Q => fun j : Fin n => A i j) = _
  rw [FinDist.pi_pmf]
  simp only [bernoulliVecDist, FinDist.pi_pmf, bernoulliDist]

open scoped Classical in
/-- Finite-sum form of the sparse Bernoulli matrix bound, using the matrix's entry weights. -/
theorem sum_bernoulliWeight_not_noLightCodeword_le {Q n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hphalf : p ≤ 1 / 2) (hQ : 40 * n ≤ Q)
    (hN : 32 * Real.log n ≤ (Q : ℝ) * p) :
    (∑ A ∈ univ.filter (fun A : Matrix (Fin Q) (Fin n) (ZMod 2) =>
        ¬ NoLightCodeword A ((Q : ℝ) * p)), ∏ i, ∏ j, if A i j = 0 then 1 - p else p) ≤
      2 / (n : ℝ) + Real.exp (-(n : ℝ) / 2) := by
  classical
  simpa only [FinDist.prob, sum_filter, bernoulliMatrixDist_pmf_eq_prod] using
    bernoulliMatrixDist_prob_not_noLightCodeword hp hphalf hQ hN

end Cslib.Circuits.Linear.MatroidGirthLB

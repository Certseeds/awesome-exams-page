module

public import awesome_exams.ma212.final.y2023_spring.p2_7.statement
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.TypeStar

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p2_7

public section

private lemma sampleMin_mem {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    sampleMin27 x ∈ Finset.univ.image x := by
  unfold sampleMin27
  exact Finset.min'_mem _ _

private lemma exists_eq_sampleMin {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∃ i : ι, x i = sampleMin27 x := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (sampleMin_mem x)
  exact ⟨i, hi⟩

private lemma sampleMin_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (i : ι) :
    sampleMin27 x ≤ x i := by
  unfold sampleMin27
  refine Finset.min'_le _ (x i) ?_
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private lemma likelihood_eq_inv_pow {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hle : ∀ i : ι, x i ≤ 1) {θ : ℝ}
    (hθ1 : θ < 1) (hθm : θ ≤ sampleMin27 x) :
    likelihood27 x θ = ((1 - θ)⁻¹) ^ Fintype.card ι := by
  rw [likelihood27, ite_eq_left hθ1]
  have hf : ∀ i : ι, uniformDensity27 θ (x i) = (1 - θ)⁻¹ := by
    intro i
    have hθx : θ ≤ x i := le_trans hθm (sampleMin_le x i)
    have hx1 : x i ≤ 1 := hle i
    simp [uniformDensity27, hθx, hx1]
  simp_rw [hf]
  rw [Finset.prod_const]
  simp

private lemma likelihood_pos_at_min {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hle : ∀ i : ι, x i ≤ 1) (hm : sampleMin27 x < 1) :
    0 < likelihood27 x (sampleMin27 x) := by
  rw [likelihood_eq_inv_pow x hle hm le_rfl]
  exact pow_pos (inv_pos.mpr (by linarith)) _

private lemma likelihood_eq_zero_of_ge_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) {θ : ℝ} (hθ1 : ¬ θ < 1) :
    likelihood27 x θ = 0 := by
  rw [likelihood27, ite_eq_right hθ1]

private lemma likelihood_eq_zero_of_gt_min {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (_hle : ∀ i : ι, x i ≤ 1) {θ : ℝ}
    (hθ1 : θ < 1) (hθm : sampleMin27 x < θ) :
    likelihood27 x θ = 0 := by
  rw [likelihood27, ite_eq_left hθ1]
  obtain ⟨i, hi⟩ := exists_eq_sampleMin x
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hnot : ¬ θ ≤ x i := by
    rw [hi]; exact not_le.mpr hθm
  simp [uniformDensity27, hnot]

private lemma likelihood_le_at_min {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hle : ∀ i : ι, x i ≤ 1) (hm : sampleMin27 x < 1)
    (θ : ℝ) :
    likelihood27 x θ ≤ likelihood27 x (sampleMin27 x) := by
  have hpos := likelihood_pos_at_min x hle hm
  by_cases hθ1 : θ < 1
  · by_cases hθm : θ ≤ sampleMin27 x
    · rw [likelihood_eq_inv_pow x hle hθ1 hθm,
        likelihood_eq_inv_pow x hle hm le_rfl]
      have hle' : (1 - θ)⁻¹ ≤ (1 - sampleMin27 x)⁻¹ := by
        rw [inv_le_inv₀ (by linarith) (by linarith)]
        linarith
      exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hle' _
    · have hlt : sampleMin27 x < θ := lt_of_not_ge hθm
      rw [likelihood_eq_zero_of_gt_min x hle hθ1 hlt]
      exact le_of_lt hpos
  · rw [likelihood_eq_zero_of_ge_one x hθ1]
    exact le_of_lt hpos

private lemma likelihood_lt_at_min {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hle : ∀ i : ι, x i ≤ 1) (hm : sampleMin27 x < 1)
    {θ : ℝ} (hθ1 : θ < 1) (hθm : θ < sampleMin27 x) :
    likelihood27 x θ < likelihood27 x (sampleMin27 x) := by
  rw [likelihood_eq_inv_pow x hle hθ1 (le_of_lt hθm),
    likelihood_eq_inv_pow x hle hm le_rfl]
  have hlt' : (1 - θ)⁻¹ < (1 - sampleMin27 x)⁻¹ := by
    rw [inv_lt_inv₀ (by linarith) (by linarith)]
    linarith
  exact pow_lt_pow_left₀ hlt' (inv_nonneg.mpr (by linarith)) (Fintype.card_ne_zero)

theorem p2_7 : p2_7_stmt := by
  intro ι _ _ x hle hm θHat
  constructor
  · intro hM
    have hpos := likelihood_pos_at_min x hle hm
    have hle_lik : likelihood27 x (sampleMin27 x) ≤ likelihood27 x θHat := hM _
    have hθpos : 0 < likelihood27 x θHat := lt_of_lt_of_le hpos hle_lik
    have hθ1 : θHat < 1 := by
      by_contra h
      have h0 := likelihood_eq_zero_of_ge_one x h
      linarith
    have hθm : θHat ≤ sampleMin27 x := by
      by_contra h
      have hgt : sampleMin27 x < θHat := lt_of_not_ge h
      have h0 := likelihood_eq_zero_of_gt_min x hle hθ1 hgt
      linarith
    by_contra hne
    have hlt : θHat < sampleMin27 x := lt_of_le_of_ne hθm hne
    have hstrict := likelihood_lt_at_min x hle hm hθ1 hlt
    linarith
  · intro hEq
    subst θHat
    exact likelihood_le_at_min x hle hm

end

end awesome_exams.ma212.final.y2023_spring.p2_7

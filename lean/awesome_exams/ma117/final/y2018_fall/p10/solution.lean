module

public import awesome_exams.ma117.final.y2018_fall.p10.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p10

open scoped Topology

public section

private noncomputable def dy (x : ℝ) : ℝ := 12 * (x - 1) * (x - 3)

private lemma hasDerivAt_y (x : ℝ) : HasDerivAt y (dy x) x := by
  unfold y dy
  have h1 : HasDerivAt (fun z : ℝ => 6 - 2 * z) (-2) x := by
    have h := (hasDerivAt_id x).const_mul (2 : ℝ)
    have h2 := (hasDerivAt_const x (6 : ℝ)).sub h
    convert h2 using 1
    · ext z
      simp [Pi.sub_apply, id_eq]
    · ring
  have hsq : HasDerivAt (fun z : ℝ => (6 - 2 * z) ^ 2) (2 * (6 - 2 * x) ^ 1 * (-2)) x := by
    convert h1.pow 2 using 1
  have hmul := (hasDerivAt_id x).mul hsq
  convert hmul using 1
  · ext z
    rfl
  · simp only [id_eq, pow_one]
    ring

private lemma deriv_y_eq : deriv y = dy := by
  funext x
  exact (hasDerivAt_y x).deriv

private lemma hasDerivAt_dy (x : ℝ) : HasDerivAt dy (24 * (x - 2)) x := by
  unfold dy
  have h1 : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
    simpa using (hasDerivAt_id x).sub_const 1
  have h2 : HasDerivAt (fun z : ℝ => z - 3) 1 x := by
    simpa using (hasDerivAt_id x).sub_const 3
  have hprod := h1.mul h2
  have h12 := hprod.const_mul 12
  convert h12 using 1
  · ext z
    simp [Pi.mul_apply]
    ring
  · ring

private lemma deriv_deriv_y_eq : deriv (deriv y) = fun x : ℝ => 24 * (x - 2) := by
  rw [deriv_y_eq]
  funext x
  exact (hasDerivAt_dy x).deriv

private lemma y_two : y 2 = 8 := by norm_num [y]

private lemma localMax_not_three (h3 : IsLocalMax y 3) : False := by
  rw [show IsLocalMax y 3 ↔ ∀ᶠ t in 𝓝 (3 : ℝ), y t ≤ y 3 from Iff.rfl] at h3
  rw [Metric.eventually_nhds_iff] at h3
  rcases h3 with ⟨ε, hε, hball⟩
  let t : ℝ := 3 + ε / 2
  have hdist : dist t 3 < ε := by
    rw [Real.dist_eq]
    have ht : t - 3 = ε / 2 := by dsimp [t]; ring
    rw [ht, abs_of_pos (by linarith)]
    linarith
  have hle : y t ≤ y 3 := hball hdist
  have hy3 : y 3 = 0 := by norm_num [y]
  have hpos : 0 < y t := by
    dsimp [y, t]
    have htpos : 0 < 3 + ε / 2 := by linarith
    have hterm : 6 - 2 * (3 + ε / 2) = -ε := by ring
    rw [hterm]
    have hsq : 0 < (-ε) ^ 2 := sq_pos_of_ne_zero (by linarith)
    exact mul_pos htpos hsq
  linarith

private lemma localMin_not_one (h1 : IsLocalMin y 1) : False := by
  rw [show IsLocalMin y 1 ↔ ∀ᶠ t in 𝓝 (1 : ℝ), y 1 ≤ y t from Iff.rfl] at h1
  rw [Metric.eventually_nhds_iff] at h1
  rcases h1 with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) 1
  have hδpos : 0 < δ := lt_min (by linarith) one_pos
  have hδle : δ ≤ ε / 2 := min_le_left _ _
  have hδle1 : δ ≤ 1 := min_le_right _ _
  let t : ℝ := 1 + δ / 2
  have hdist : dist t 1 < ε := by
    rw [Real.dist_eq]
    have ht : t - 1 = δ / 2 := by dsimp [t]; ring
    rw [ht, abs_of_pos (by linarith)]
    linarith
  have hle : y 1 ≤ y t := hball hdist
  have hy1 : y 1 = 16 := by norm_num [y]
  have hlt : y t < 16 := by
    have hfac : y t - 16 = 4 * (t - 1) ^ 2 * (t - 4) := by
      unfold y
      ring
    have htne : t - 1 ≠ 0 := by dsimp [t]; linarith
    have hsqpos : 0 < (t - 1) ^ 2 := sq_pos_of_ne_zero htne
    have htlt4 : t - 4 < 0 := by dsimp [t]; linarith
    have hneg : 4 * (t - 1) ^ 2 * (t - 4) < 0 := by
      have h4 : 0 < 4 * (t - 1) ^ 2 := mul_pos (by norm_num) hsqpos
      exact mul_neg_of_pos_of_neg h4 htlt4
    linarith
  linarith

private lemma no_global_max : ¬ ∃ x : ℝ, ∀ t : ℝ, y t ≤ y x := by
  rintro ⟨x0, hx0⟩
  let t : ℝ := max (|y x0| + 2) 10
  have ht10 : (10 : ℝ) ≤ t := le_max_right _ _
  have htx : |y x0| + 2 ≤ t := le_max_left _ _
  have htpos : 0 < t := by linarith
  have hbound : t ^ 3 ≤ y t := by
    have hsq : t ^ 2 ≤ (6 - 2 * t) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq htpos.le
    unfold y
    calc t ^ 3 = t * t ^ 2 := by ring
      _ ≤ t * (6 - 2 * t) ^ 2 := hmul
  have ht3ge : t ≤ t ^ 3 := by nlinarith [sq_nonneg t, htpos]
  have habs : y x0 ≤ |y x0| := le_abs_self (y x0)
  have hgt : y x0 < y t := by linarith
  have := hx0 t
  linarith

private lemma no_global_min : ¬ ∃ x : ℝ, ∀ t : ℝ, y x ≤ y t := by
  rintro ⟨x0, hx0⟩
  let t : ℝ := -max (|y x0| + 2) 10
  have ht10 : t ≤ -10 := by
    have : (10 : ℝ) ≤ max (|y x0| + 2) 10 := le_max_right _ _
    dsimp [t]
    linarith
  have htx : t ≤ -( |y x0| + 2) := by
    have : |y x0| + 2 ≤ max (|y x0| + 2) 10 := le_max_left _ _
    dsimp [t]
    linarith
  have htneg : t < 0 := by linarith
  have hpoly : 0 < 4 * t ^ 2 - 24 * t + 35 := by nlinarith
  have hdiff : y t - t = t * (4 * t ^ 2 - 24 * t + 35) := by
    unfold y
    ring
  have hlt : y t < t := by
    have hneg : y t - t < 0 := by
      rw [hdiff]
      exact mul_neg_of_neg_of_pos htneg hpoly
    linarith
  have hob : -|y x0| ≤ y x0 := neg_abs_le (y x0)
  have hgt : y t < y x0 := by linarith
  have := hx0 t
  linarith

theorem p10_1 : p10_1_stmt := by
  have hmax1 : IsLocalMax y 1 := by
    apply isLocalMax_of_deriv_deriv_neg
    · rw [deriv_deriv_y_eq]
      norm_num
    · rw [deriv_y_eq]
      unfold dy
      norm_num
    · exact (hasDerivAt_y 1).continuousAt
  have hmin3 : IsLocalMin y 3 := by
    apply isLocalMin_of_deriv_deriv_pos
    · rw [deriv_deriv_y_eq]
      norm_num
    · rw [deriv_y_eq]
      unfold dy
      norm_num
    · exact (hasDerivAt_y 3).continuousAt
  have hy1 : y 1 = 16 := by norm_num [y]
  have hy3 : y 3 = 0 := by norm_num [y]
  have huniqMax : ∀ x : ℝ, IsLocalMax y x → x = 1 := by
    intro x hx
    have hdx : deriv y x = 0 := hx.deriv_eq_zero
    rw [deriv_y_eq] at hdx
    unfold dy at hdx
    rcases mul_eq_zero.mp hdx with hA | hB
    · rcases mul_eq_zero.mp hA with h12 | hx1
      · norm_num at h12
      · linarith
    · have hx3 : x = 3 := by linarith
      subst x
      exact (localMax_not_three hx).elim
  have huniqMin : ∀ x : ℝ, IsLocalMin y x → x = 3 := by
    intro x hx
    have hdx : deriv y x = 0 := hx.deriv_eq_zero
    rw [deriv_y_eq] at hdx
    unfold dy at hdx
    rcases mul_eq_zero.mp hdx with hA | hB
    · rcases mul_eq_zero.mp hA with h12 | hx1
      · norm_num at h12
      · have hx1e : x = 1 := by linarith
        subst x
        exact (localMin_not_one hx).elim
    · linarith
  have hd2zero : deriv (deriv y) 2 = 0 := by
    rw [deriv_deriv_y_eq]
    norm_num
  have hd2neg : ∀ x : ℝ, x < 2 → deriv (deriv y) x < 0 := by
    intro x hx
    rw [deriv_deriv_y_eq]
    nlinarith
  have hd2pos : ∀ x : ℝ, 2 < x → 0 < deriv (deriv y) x := by
    intro x hx
    rw [deriv_deriv_y_eq]
    nlinarith
  exact ⟨hmax1, hy1, hmin3, hy3, huniqMax, huniqMin, no_global_max, no_global_min,
    y_two, hd2zero, hd2neg, hd2pos⟩

private lemma y_eq_zero_iff (x : ℝ) : y x = 0 ↔ x = 0 ∨ x = 3 := by
  unfold y
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hx | hsq
    · exact Or.inl hx
    · right
      have h0 : 6 - 2 * x = 0 := sq_eq_zero_iff.mp hsq
      linarith
  · rintro (rfl | rfl) <;> norm_num

private lemma y_zero : y 0 = 0 := by norm_num [y]

theorem p10 : p10_stmt := ⟨p10_1, y_eq_zero_iff, y_zero⟩

end

end awesome_exams.ma117.final.y2018_fall.p10

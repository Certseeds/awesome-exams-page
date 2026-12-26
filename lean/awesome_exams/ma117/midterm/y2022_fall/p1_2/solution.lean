module

public import awesome_exams.ma117.midterm.y2022_fall.p1_2.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p1_2

open Filter Topology MeasureTheory

public section

private lemma asymptote_linear_coeff {r : ℝ → ℝ} {k b : ℝ}
    (hr : ∀ᶠ x : ℝ in atTop, |r x| ≤ 1)
    (hlim : Tendsto (fun x : ℝ => (x + r x) - (k * x + b)) atTop (𝓝 0)) :
    k = 1 ∧ Tendsto r atTop (𝓝 b) := by
  have hdiv_r : Tendsto (fun x : ℝ => r x / x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => x⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [hr, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hxpos : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
    rw [inv_mul_cancel₀ (ne_of_gt hxpos)]
    exact hx
  have hq : Tendsto (fun x : ℝ => ((x + r x) - (k * x + b)) / x) atTop (𝓝 0) := by
    have h := hlim.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [div_eq_mul_inv] using h
  have hq' : Tendsto (fun x : ℝ => (1 - k) + r x / x - b / x) atTop (𝓝 (1 - k)) := by
    have hbdiv : Tendsto (fun x : ℝ => b / x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun _ : ℝ => b) atTop (𝓝 b) := tendsto_const_nhds
      have h2 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h := h1.mul h2
      simpa [div_eq_mul_inv] using h
    have hconst : Tendsto (fun _ : ℝ => (1 - k : ℝ)) atTop (𝓝 (1 - k)) := tendsto_const_nhds
    have h := (hconst.add hdiv_r).sub hbdiv
    simpa using h
  have heq : (fun x : ℝ => ((x + r x) - (k * x + b)) / x) =ᶠ[atTop]
      fun x : ℝ => (1 - k) + r x / x - b / x := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
    have hxne : x ≠ 0 := by linarith
    field_simp [hxne]
    ring
  have hq2 : Tendsto (fun x : ℝ => ((x + r x) - (k * x + b)) / x) atTop (𝓝 (1 - k)) :=
    Filter.Tendsto.congr' heq.symm hq'
  have hzero : (0 : ℝ) = 1 - k := tendsto_nhds_unique hq hq2
  have hk : k = 1 := by linarith
  refine ⟨hk, ?_⟩
  have hlim' : Tendsto (fun x : ℝ => r x - b) atTop (𝓝 0) := by
    have h := hlim
    simp only [hk, one_mul] at h
    convert h using 2
    ring
  have h := hlim'.add (tendsto_const_nhds (x := b))
  simpa using h

private lemma tendsto_seq_pi_add (m : ℝ) :
    Tendsto (fun n : ℕ => m + (n : ℝ) * (2 * Real.pi)) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    h1.atTop_mul_const (by positivity)
  have h3 := h2.atTop_add (tendsto_const_nhds (x := m))
  simpa [add_comm] using h3

private lemma not_tendsto_of_two_seq {r : ℝ → ℝ} {c1 c2 b : ℝ} {u v : ℕ → ℝ}
    (hru : ∀ n, r (u n) = c1) (hrv : ∀ n, r (v n) = c2) (hne : c1 ≠ c2)
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) :
    ¬ Tendsto r atTop (𝓝 b) := by
  intro h
  have h1 : Tendsto (fun n : ℕ => r (u n)) atTop (𝓝 b) := h.comp hu
  have h1c : Tendsto (fun n : ℕ => r (u n)) atTop (𝓝 c1) := by
    have : (fun n : ℕ => r (u n)) = fun _ => c1 := by
      funext n; exact hru n
    rw [this]; exact tendsto_const_nhds
  have hb1 : b = c1 := tendsto_nhds_unique h1 h1c
  have h2 : Tendsto (fun n : ℕ => r (v n)) atTop (𝓝 b) := h.comp hv
  have h2c : Tendsto (fun n : ℕ => r (v n)) atTop (𝓝 c2) := by
    have : (fun n : ℕ => r (v n)) = fun _ => c2 := by
      funext n; exact hrv n
    rw [this]; exact tendsto_const_nhds
  have hb2 : b = c2 := tendsto_nhds_unique h2 h2c
  exact hne (hb1.symm.trans hb2)

private lemma not_tendsto_sin_atTop (b : ℝ) : ¬ Tendsto Real.sin atTop (𝓝 b) := by
  refine not_tendsto_of_two_seq (r := Real.sin) (c1 := 1) (c2 := -1)
    (u := fun n : ℕ => Real.pi / 2 + (n : ℝ) * (2 * Real.pi))
    (v := fun n : ℕ => 3 * Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) ?_ ?_ (by norm_num) ?_ ?_
  · intro n
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · intro n
    have harg : 3 * Real.pi / 2 + (n : ℝ) * (2 * Real.pi) =
        (Real.pi / 2 + Real.pi) + (n : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  · exact tendsto_seq_pi_add (Real.pi / 2)
  · exact tendsto_seq_pi_add (3 * Real.pi / 2)

private lemma not_tendsto_inv_two_add_sin_atTop (b : ℝ) :
    ¬ Tendsto (fun x : ℝ => (2 + Real.sin x)⁻¹) atTop (𝓝 b) := by
  refine not_tendsto_of_two_seq (r := fun x : ℝ => (2 + Real.sin x)⁻¹)
    (c1 := (1 / 3 : ℝ)) (c2 := 1)
    (u := fun n : ℕ => Real.pi / 2 + (n : ℝ) * (2 * Real.pi))
    (v := fun n : ℕ => 3 * Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) ?_ ?_ (by norm_num) ?_ ?_
  · intro n
    have hs : Real.sin (Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) = 1 := by
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [hs]
    norm_num
  · intro n
    have hs : Real.sin (3 * Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) = -1 := by
      have harg : 3 * Real.pi / 2 + (n : ℝ) * (2 * Real.pi) =
          (Real.pi / 2 + Real.pi) + (n : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs]
    norm_num
  · exact tendsto_seq_pi_add (Real.pi / 2)
  · exact tendsto_seq_pi_add (3 * Real.pi / 2)

theorem p1_2 : p1_2_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · have hg : Tendsto (fun x : ℝ => (1 - x * Real.sin x) / (x ^ 3 + Real.sin x))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ => 4 / x ^ 2) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
        have hxpos : 0 < x := by linarith
        have hx3 : (8 : ℝ) ≤ x ^ 3 := by
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 3
          norm_num at h
          exact h
        have hxsin_le : x * Real.sin x ≤ x := by
          have h := mul_le_mul_of_nonneg_left (Real.sin_le_one x) (le_of_lt hxpos)
          simpa using h
        have hxsin_ge : -x ≤ x * Real.sin x := by
          have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin x) (le_of_lt hxpos)
          simpa using h
        have hnum : |1 - x * Real.sin x| ≤ 2 * x := by
          rw [abs_le]
          constructor <;> linarith
        have hden_ge : x ^ 3 / 2 ≤ x ^ 3 + Real.sin x := by
          linarith [Real.neg_one_le_sin x]
        have hden_pos : 0 < x ^ 3 + Real.sin x := by
          have : (0 : ℝ) < x ^ 3 / 2 := by positivity
          linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
        calc |1 - x * Real.sin x| / (x ^ 3 + Real.sin x)
            ≤ (2 * x) / (x ^ 3 + Real.sin x) :=
              div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
          _ ≤ (2 * x) / (x ^ 3 / 2) := by
              apply div_le_div_of_nonneg_left
              · positivity
              · positivity
              · exact hden_ge
          _ = 4 / x ^ 2 := by
              field_simp [ne_of_gt hxpos]
              ring
      · have hx2 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
          Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
        exact hx2.const_div_atTop 4
    have heq : (fun x : ℝ => (1 - x * Real.sin x) / (x ^ 3 + Real.sin x)) =ᶠ[atTop]
        fun x : ℝ => (x ^ 4 + 1) / (x ^ 3 + Real.sin x) - x := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hx3 : (8 : ℝ) ≤ x ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 3
        norm_num at h
        exact h
      have hden_pos : 0 < x ^ 3 + Real.sin x := by
        linarith [Real.neg_one_le_sin x]
      have hden_ne : x ^ 3 + Real.sin x ≠ 0 := ne_of_gt hden_pos
      field_simp [hden_ne]
      ring
    exact Filter.Tendsto.congr' heq hg
  · rintro ⟨k, b, hk⟩
    have hr : ∀ᶠ x : ℝ in atTop, |Real.sin x| ≤ 1 :=
      Filter.Eventually.of_forall fun x => Real.abs_sin_le_one x
    obtain ⟨hk1, hsinlim⟩ := asymptote_linear_coeff (r := Real.sin) hr hk
    exact not_tendsto_sin_atTop b hsinlim
  · rintro ⟨k, b, hk⟩
    have hr : ∀ᶠ x : ℝ in atTop, |(2 + Real.sin x)⁻¹| ≤ 1 := by
      filter_upwards with x
      have hge : (1 : ℝ) ≤ 2 + Real.sin x := by linarith [Real.neg_one_le_sin x]
      have hpos : 0 < 2 + Real.sin x := by linarith
      have hinv_pos : 0 < (2 + Real.sin x)⁻¹ := inv_pos.mpr hpos
      have hinv_le : (2 + Real.sin x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      rw [abs_of_pos hinv_pos]
      exact hinv_le
    obtain ⟨hk1, hinvlim⟩ := asymptote_linear_coeff
      (r := fun x : ℝ => (2 + Real.sin x)⁻¹) hr hk
    exact not_tendsto_inv_two_add_sin_atTop b hinvlim


end

end awesome_exams.ma117.midterm.y2022_fall.p1_2

module

public import awesome_exams.ma127.midterm.y2018_spring_2.p4.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p4

open Filter
open scoped Topology

@[expose] public section

private lemma log_ratio_bound {x : ℝ} (hx : x ≠ 0) :
    |Real.log (1 + x ^ 2) / x ^ 2 - 1| ≤ x ^ 2 / 2 := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hu : 0 ≤ x ^ 2 := le_of_lt hx2
  have hlog_le : Real.log (1 + x ^ 2) ≤ x ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2)
    linarith
  have hlog_ge : x ^ 2 - x ^ 4 / 2 ≤ Real.log (1 + x ^ 2) := by
    have h := Real.le_log_one_add_of_nonneg (x := x ^ 2) hu
    have hineq : x ^ 2 - x ^ 4 / 2 ≤ 2 * x ^ 2 / (x ^ 2 + 2) := by
      have hpos : 0 < x ^ 2 + 2 := by positivity
      rw [le_div_iff₀ hpos]
      nlinarith [pow_nonneg hu 3]
    linarith
  have hdiv_ge : 1 - x ^ 2 / 2 ≤ Real.log (1 + x ^ 2) / x ^ 2 := by
    have h := div_le_div_of_nonneg_right hlog_ge (le_of_lt hx2)
    have hval : (x ^ 2 - x ^ 4 / 2) / x ^ 2 = 1 - x ^ 2 / 2 := by
      field_simp [hx2.ne']
    rwa [hval] at h
  have hdiv_le : Real.log (1 + x ^ 2) / x ^ 2 ≤ 1 := by
    have h := div_le_div_of_nonneg_right hlog_le (le_of_lt hx2)
    have hval : x ^ 2 / x ^ 2 = 1 := div_self hx2.ne'
    rwa [hval] at h
  rw [abs_le]
  constructor <;> linarith [hdiv_ge, hdiv_le, sq_nonneg x]

private lemma cos_ratio_bound {x : ℝ} (hx : x ≠ 0) (hx1 : |x| ≤ 1) :
    |(1 - Real.cos x) / x ^ 2 - 1 / 2| ≤ (5 / 96 : ℝ) * x ^ 2 := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hcos := Real.cos_bound hx1
  have h4 : |x| ^ 4 = x ^ 4 := by
    rw [← abs_pow]
    exact abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)
  rw [h4, mul_comm] at hcos
  have hnum : |(1 - Real.cos x) - x ^ 2 / 2| ≤ (5 / 96 : ℝ) * x ^ 4 := by
    have hneg : (1 - Real.cos x) - x ^ 2 / 2 =
        -(Real.cos x - (1 - x ^ 2 / 2)) := by ring
    rw [hneg, abs_neg]
    exact hcos
  have hratio_eq : (1 - Real.cos x) / x ^ 2 - 1 / 2 =
      ((1 - Real.cos x) - x ^ 2 / 2) / x ^ 2 := by
    field_simp [hx2.ne']
  rw [hratio_eq, abs_div, abs_of_pos hx2]
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hx2)
  have hrhs : (5 / 96 : ℝ) * x ^ 4 / x ^ 2 = (5 / 96 : ℝ) * x ^ 2 := by
    field_simp [hx2.ne']
  rwa [hrhs] at hdiv

theorem p4 : p4_stmt := by
  unfold p4_stmt
  have hx2_tendsto : Tendsto (fun x : ℝ => x ^ 2 / 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ => x ^ 2 / 2) := by fun_prop
    have h := (hcont.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  have hlog_diff : Tendsto (fun x : ℝ => |Real.log (1 + x ^ 2) / x ^ 2 - 1|)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hx2_tendsto
    · filter_upwards with x
      exact abs_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hxne : x ≠ 0 := by simpa using hx
      exact log_ratio_bound hxne
  have hlog_ratio : Tendsto (fun x : ℝ => Real.log (1 + x ^ 2) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hlog_diff
  have hcos_diff : Tendsto (fun x : ℝ => |(1 - Real.cos x) / x ^ 2 - 1 / 2|)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hg : Tendsto (fun x : ℝ => (5 / 96 : ℝ) * x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ => (5 / 96 : ℝ) * x ^ 2) := by fun_prop
      have h := (hcont.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using h
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards with x
      exact abs_nonneg _
    · have hball : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Metric.closedBall (0 : ℝ) 1 :=
        Metric.closedBall_mem_nhds 0 zero_lt_one
      have hev1 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| ≤ 1 := by
        filter_upwards [hball.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))] with x hx
        simpa [Metric.mem_closedBall, Real.dist_eq] using hx
      filter_upwards [self_mem_nhdsWithin, hev1] with x hxne hx1
      have hxne' : x ≠ 0 := by simpa using hxne
      exact cos_ratio_bound hxne' hx1
  have hcos_ratio : Tendsto (fun x : ℝ => (1 - Real.cos x) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hcos_diff
  have hquot : Tendsto (fun x : ℝ => (Real.log (1 + x ^ 2) / x ^ 2) /
      ((1 - Real.cos x) / x ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
    have h := hlog_ratio.div hcos_ratio (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hfun : (fun x : ℝ => Real.log (1 + x ^ 2) / x ^ 2) /
        (fun x : ℝ => (1 - Real.cos x) / x ^ 2) =
        fun x : ℝ => (Real.log (1 + x ^ 2) / x ^ 2) /
          ((1 - Real.cos x) / x ^ 2) := rfl
    have hlim : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    rw [hfun, hlim] at h
    exact h
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxne : x ≠ 0 := by simpa using hx
  have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hxne
  rw [div_div_div_cancel_right₀ hx2ne]

end

end awesome_exams.ma127.midterm.y2018_spring_2.p4

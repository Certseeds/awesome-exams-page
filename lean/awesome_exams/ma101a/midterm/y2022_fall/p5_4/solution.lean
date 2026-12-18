module

public import awesome_exams.ma101a.midterm.y2022_fall.p5_4.statement
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2022_fall.p5_4

open Filter
open scoped Topology

public section

/-- 第 5-4 题（判断题，答案“错”）：取 $g(x)=h(x)=x$，二者在 $(0,\infty)$ 一致连续，
但 $g(x)h(x)=x^2$ 在 $(0,\infty)$ 不一致连续。 -/
theorem p5_4 : p5_4_stmt := by
  unfold p5_4_stmt
  intro h
  have h_id : UniformContinuousOn (fun x : ℝ => x) (Set.Ioi (0 : ℝ)) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    exact ⟨ε, hε, fun x _hx y _hy hxy => hxy⟩
  have h_prod : UniformContinuousOn (fun x : ℝ => x * x) (Set.Ioi (0 : ℝ)) :=
    h (fun x : ℝ => x) (fun x : ℝ => x) h_id h_id
  rw [Metric.uniformContinuousOn_iff] at h_prod
  obtain ⟨δ, hδ, hball⟩ := h_prod 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (one_div_pos.mpr hδ) hn
  have hδn : 1 < δ * (n : ℝ) := by
    rw [div_lt_iff₀ hδ] at hn
    nlinarith
  have hlt : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnpos]
    nlinarith
  have hxy : dist (n : ℝ) ((n : ℝ) + 1 / (n : ℝ)) < δ := by
    rw [Real.dist_eq]
    have hdiff : (n : ℝ) - ((n : ℝ) + 1 / (n : ℝ)) = -(1 / (n : ℝ)) := by ring
    rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hnpos)]
    exact hlt
  have hdist :=
    hball (n : ℝ) (by simpa [Set.mem_Ioi] using hnpos) ((n : ℝ) + 1 / (n : ℝ))
      (by
        rw [Set.mem_Ioi]
        have h1 : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hnpos
        linarith) hxy
  have hge : (2 : ℝ) ≤
      dist ((n : ℝ) * (n : ℝ)) (((n : ℝ) + 1 / (n : ℝ)) * ((n : ℝ) + 1 / (n : ℝ))) := by
    rw [Real.dist_eq]
    have hdiff : (n : ℝ) * (n : ℝ) -
        ((n : ℝ) + 1 / (n : ℝ)) * ((n : ℝ) + 1 / (n : ℝ)) = -(2 + 1 / (n : ℝ) ^ 2) := by
      field_simp [hnpos.ne']
      ring
    rw [hdiff, abs_neg]
    have hpos : (0 : ℝ) ≤ 2 + 1 / (n : ℝ) ^ 2 := by positivity
    rw [abs_of_nonneg hpos]
    have hnonneg : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    linarith
  linarith

end

end awesome_exams.ma101a.midterm.y2022_fall.p5_4

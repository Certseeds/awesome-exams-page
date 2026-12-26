module

public import awesome_exams.ma127.midterm.y2025_spring.p2_2.statement
import Mathlib.Analysis.Normed.Ring.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_2

@[expose] public section

open Filter
open scoped Topology

theorem p2_2 : p2_2_stmt := by
  intro a ha hcont
  by_contra hne
  have hc : Real.sqrt a - 1 ≠ 0 := by
    intro h
    apply hne
    have h1 : Real.sqrt a = 1 := by linarith
    have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    rw [h1] at h2
    norm_num at h2
    exact h2.symm
  have hpair : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    Filter.Tendsto.prodMk_nhds (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0))
      tendsto_const_nhds
  have hlim : Tendsto (fun t : ℝ => f22 a (t, 0)) (𝓝 0) (𝓝 0) := by
    have h := hcont.tendsto.comp hpair
    simpa [Function.comp_def, f22] using h
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |f22 a (t, 0)| < 1 := by
    have h := (Metric.tendsto_nhds.mp hlim) 1 one_pos
    simpa [Real.dist_eq] using h
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  let t := min (δ / 2) (Real.sqrt |Real.sqrt a - 1| / 2)
  have habs : 0 < |Real.sqrt a - 1| := abs_pos.mpr hc
  have htpos : 0 < t := lt_min (half_pos hδpos) (half_pos (Real.sqrt_pos.mpr habs))
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
  have hlt1 := hδ htδ
  have htne : t ≠ 0 := htpos.ne'
  have hval : f22 a (t, 0) = (Real.sqrt a - 1) / t ^ 2 := by
    have hpairne : (t, (0 : ℝ)) ≠ ((0 : ℝ), (0 : ℝ)) := by
      intro h
      exact htne (congrArg Prod.fst h)
    simp [f22, hpairne]
  have ht2_pos : 0 < t ^ 2 := by positivity
  have ht2_le : t ^ 2 ≤ |Real.sqrt a - 1| / 4 := by
    have htle : t ≤ Real.sqrt |Real.sqrt a - 1| / 2 := min_le_right _ _
    have hsq : (Real.sqrt |Real.sqrt a - 1| / 2) ^ 2 = |Real.sqrt a - 1| / 4 := by
      rw [div_pow, Real.sq_sqrt habs.le]
      norm_num
    calc t ^ 2 ≤ (Real.sqrt |Real.sqrt a - 1| / 2) ^ 2 :=
          pow_le_pow_left₀ htpos.le htle 2
      _ = |Real.sqrt a - 1| / 4 := hsq
  have hge : 1 ≤ |f22 a (t, 0)| := by
    rw [hval, abs_div, abs_of_pos ht2_pos]
    rw [le_div_iff₀ ht2_pos]
    linarith
  linarith

end

end awesome_exams.ma127.midterm.y2025_spring.p2_2

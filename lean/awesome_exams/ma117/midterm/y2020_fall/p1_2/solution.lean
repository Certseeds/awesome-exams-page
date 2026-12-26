module

public import awesome_exams.ma117.midterm.y2020_fall.p1_2.statement
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Algebra.Ring.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2020_fall.p1_2

open Filter Topology

public section

theorem p1_2 : p1_2_stmt := by
  intro a b
  constructor
  · intro h
    let F : ℝ → ℝ := fun x => (x ^ 2 + 1) / (x + 1) - a * x - b
    have hqx : Tendsto (fun x : ℝ => F x / x) atTop (nhds 0) := by
      have hF : Tendsto F atTop (nhds (1 / 2)) := h
      exact hF.div_atTop tendsto_id
    have heq : (fun x : ℝ => F x / x) =ᶠ[atTop]
        fun x : ℝ => (1 - a) + (-1 - b) / x + 2 / (x * (x + 1)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (1 : ℝ)] with x hx0 hx1
      have hxne : x ≠ 0 := ne_of_gt hx0
      have hx1ne : x + 1 ≠ 0 := by linarith
      simp only [F]
      field_simp [hxne, hx1ne]
      ring
    have h1 : Tendsto (fun x : ℝ => (-1 - b) / x) atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop (l := atTop) (g := fun x : ℝ => x) tendsto_id (-1 - b)
    have hx1 : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id
    have hxprod : Tendsto (fun x : ℝ => x * (x + 1)) atTop atTop :=
      Tendsto.atTop_mul_atTop₀ tendsto_id hx1
    have h2 : Tendsto (fun x : ℝ => 2 / (x * (x + 1))) atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop (l := atTop) (g := fun x : ℝ => x * (x + 1)) hxprod 2
    have hconst : Tendsto (fun _ : ℝ => (1 - a)) atTop (nhds (1 - a)) := tendsto_const_nhds
    have hlim : Tendsto (fun x : ℝ => (1 - a) + (-1 - b) / x + 2 / (x * (x + 1)))
        atTop (nhds (1 - a)) := by
      have hsum := (hconst.add h1).add h2
      simpa using hsum
    have hRHS : Tendsto (fun x : ℝ => (1 - a) + (-1 - b) / x + 2 / (x * (x + 1)))
        atTop (nhds 0) := Filter.Tendsto.congr' heq hqx
    have haeq : (1 - a) = 0 := tendsto_nhds_unique hlim hRHS
    have ha : a = 1 := by linarith
    have hF1 : Tendsto (fun x : ℝ => (x ^ 2 + 1) / (x + 1) - 1 * x - b) atTop (nhds (1 / 2)) := by
      simpa only [ha] using h
    have heq2 : (fun x : ℝ => (x ^ 2 + 1) / (x + 1) - 1 * x - b) =ᶠ[atTop]
        fun x : ℝ => (-1 - b) + 2 / (x + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
      have hx1ne : x + 1 ≠ 0 := by linarith
      field_simp [hx1ne]
      ring
    have hlin : Tendsto (fun x : ℝ => (-1 - b) + 2 / (x + 1)) atTop (nhds (-1 - b)) := by
      have hx1 : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id
      have h0 : Tendsto (fun x : ℝ => 2 / (x + 1)) atTop (nhds 0) :=
        Filter.Tendsto.const_div_atTop (l := atTop) (g := fun x : ℝ => x + 1) hx1 2
      have hconst : Tendsto (fun _ : ℝ => (-1 - b)) atTop (nhds (-1 - b)) := tendsto_const_nhds
      have hsum := hconst.add h0
      simpa using hsum
    have hlin' : Tendsto (fun x : ℝ => (-1 - b) + 2 / (x + 1)) atTop (nhds (1 / 2)) :=
      Filter.Tendsto.congr' heq2 hF1
    have hbeq : (-1 - b) = 1 / 2 := tendsto_nhds_unique hlin hlin'
    have hb : b = -3 / 2 := by linarith
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    have heq : (fun x : ℝ => (x ^ 2 + 1) / (x + 1) - (1 : ℝ) * x - (-3 / 2)) =ᶠ[atTop]
        fun x : ℝ => (1 / 2) + 2 / (x + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
      have hx1ne : x + 1 ≠ 0 := by linarith
      field_simp [hx1ne]
      ring
    have hx1 : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id
    have h0 : Tendsto (fun x : ℝ => 2 / (x + 1)) atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop (l := atTop) (g := fun x : ℝ => x + 1) hx1 2
    have hlim : Tendsto (fun x : ℝ => (1 / 2) + 2 / (x + 1)) atTop (nhds (1 / 2)) := by
      have hconst : Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) atTop
          (nhds (1 / 2 : ℝ)) := tendsto_const_nhds
      have hsum := hconst.add h0
      simpa using hsum
    exact Filter.Tendsto.congr' heq.symm hlim

end

end awesome_exams.ma117.midterm.y2020_fall.p1_2

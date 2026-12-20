module

public import awesome_exams.ma117.final.y2018_fall.p1_3.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p1_3

open Filter
open scoped Topology

public section

private lemma sin_not_tendsto_atTop (L : ℝ) :
    ¬ Tendsto Real.sin atTop (𝓝 L) := by
  intro hL
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have ha_top : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ) + Real.pi / 2) atTop atTop := by
    have hmul : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
      hnat.atTop_mul_const (by positivity)
    have h := tendsto_atTop_add_const_right atTop (Real.pi / 2) hmul
    refine Tendsto.congr (fun n => ?_) h
    ring
  have hb_top : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ) + 3 * Real.pi / 2) atTop atTop := by
    have hmul : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
      hnat.atTop_mul_const (by positivity)
    have h := tendsto_atTop_add_const_right atTop (3 * Real.pi / 2) hmul
    refine Tendsto.congr (fun n => ?_) h
    ring
  have hsa : Tendsto (fun n : ℕ => Real.sin (2 * Real.pi * (n : ℝ) + Real.pi / 2))
      atTop (𝓝 (1 : ℝ)) := by
    refine Tendsto.congr (fun n => ?_) tendsto_const_nhds
    rw [show 2 * Real.pi * (n : ℝ) + Real.pi / 2 =
      Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by ring]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsb : Tendsto (fun n : ℕ => Real.sin (2 * Real.pi * (n : ℝ) + 3 * Real.pi / 2))
      atTop (𝓝 (-1 : ℝ)) := by
    refine Tendsto.congr (fun n => ?_) tendsto_const_nhds
    rw [show 2 * Real.pi * (n : ℝ) + 3 * Real.pi / 2 =
      3 * Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by ring]
    rw [Real.sin_add_nat_mul_two_pi]
    rw [show (3 : ℝ) * Real.pi / 2 = Real.pi + Real.pi / 2 by ring]
    rw [Real.sin_add, Real.sin_pi, Real.sin_pi_div_two, Real.cos_pi, Real.cos_pi_div_two]
    norm_num
  have hLa : Tendsto (fun n : ℕ => Real.sin (2 * Real.pi * (n : ℝ) + Real.pi / 2))
      atTop (𝓝 L) := hL.comp ha_top
  have hLb : Tendsto (fun n : ℕ => Real.sin (2 * Real.pi * (n : ℝ) + 3 * Real.pi / 2))
      atTop (𝓝 L) := hL.comp hb_top
  have h1 : L = 1 := tendsto_nhds_unique hLa hsa
  have h2 : L = -1 := tendsto_nhds_unique hLb hsb
  linarith

theorem p1_3 : p1_3_stmt := by
  intro h
  have h' := h Real.sin Real.sin Real.sin
    (fun x => ⟨le_rfl, le_rfl⟩)
    (by simp)
  obtain ⟨L, hL⟩ := h'
  exact sin_not_tendsto_atTop L hL

end

end awesome_exams.ma117.final.y2018_fall.p1_3

module

public import awesome_exams.ma117.final.y2019_fall.p2_3.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p2_3

open Filter
open scoped Topology

public section

theorem p2_3 : p2_3_stmt := by
  intro f a b hpos hneg
  have h1 : Tendsto (fun x : ℝ => x - Real.sin x) (𝓝[<] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous (fun x : ℝ => x - Real.sin x) := by fun_prop
      have hc0 := hc.continuousAt (x := (0 : ℝ))
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hxlt : x < 0 := hx
      have hsin : x < Real.sin x := Real.lt_sin hxlt
      exact sub_neg.mpr hsin
  have h2 : Tendsto (fun x : ℝ => x ^ 2 + x) (𝓝[<] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous (fun x : ℝ => x ^ 2 + x) := by fun_prop
      have hc0 := hc.continuousAt (x := (0 : ℝ))
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    · have hgt : ∀ᶠ x in 𝓝[<] (0 : ℝ), -1 < x :=
        eventually_nhdsWithin_of_eventually_nhds
          (show ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), (-1 : ℝ) < x from Ioi_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin, hgt] with x hx hxgt
      have hxlt : x < 0 := hx
      have hx1 : 0 < x + 1 := by linarith
      have hrew : x ^ 2 + x = x * (x + 1) := by ring
      rw [hrew]
      exact mul_neg_of_neg_of_pos hxlt hx1
  have hcomp1 : Tendsto (fun x : ℝ => f (x - Real.sin x)) (𝓝[<] (0 : ℝ)) (𝓝 b) :=
    hneg.comp h1
  have hcomp2 : Tendsto (fun x : ℝ => f (x ^ 2 + x)) (𝓝[<] (0 : ℝ)) (𝓝 b) :=
    hneg.comp h2
  have hsum := hcomp1.add (hcomp2.const_mul 2)
  have hlim : b + 2 * b = 3 * b := by ring
  rw [hlim] at hsum
  exact hsum

end

end awesome_exams.ma117.final.y2019_fall.p2_3

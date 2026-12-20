module

public import awesome_exams.ma117.final.y2021_fall.p1_2.statement
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p1_2

open Filter
open scoped Topology

public section

private lemma eventually_pos_expr :
    (fun x : ℝ => (2 + Real.exp (1 / x)) / (1 + Real.exp (1 / x))) =ᶠ[𝓝[>] (0 : ℝ)] f1_2 := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold f1_2
  simp [hxne]

private lemma eventually_neg_expr :
    (fun x : ℝ => (2 + Real.exp (1 / x)) / (1 + Real.exp (1 / x))) =ᶠ[𝓝[<] (0 : ℝ)] f1_2 := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxne : x ≠ 0 := ne_of_lt hx
  unfold f1_2
  simp [hxne]

private lemma tendsto_inv_right :
    Tendsto (fun x : ℝ => 1 / x) (𝓝[>] (0 : ℝ)) atTop := by
  simpa [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

private lemma tendsto_inv_left :
    Tendsto (fun x : ℝ => 1 / x) (𝓝[<] (0 : ℝ)) atBot := by
  simpa [one_div] using (tendsto_inv_nhdsLT_zero (𝕜 := ℝ))

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt
  have hright_expr : Tendsto (fun x : ℝ => (2 + Real.exp (1 / x)) / (1 + Real.exp (1 / x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hExp : Tendsto (fun x : ℝ => Real.exp (1 / x)) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_exp_atTop.comp tendsto_inv_right
    have hden : Tendsto (fun x : ℝ => 1 + Real.exp (1 / x)) (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_const_nhds (x := (1 : ℝ))).add_atTop hExp
    have hfrac : Tendsto (fun x : ℝ => 1 / (1 + Real.exp (1 / x))) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
    have hlim : Tendsto (fun x : ℝ => 1 + 1 / (1 + Real.exp (1 / x))) (𝓝[>] (0 : ℝ))
        (𝓝 (1 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hfrac
      simpa using h
    have heq : (fun x : ℝ => (2 + Real.exp (1 / x)) / (1 + Real.exp (1 / x))) =
        fun x : ℝ => 1 + 1 / (1 + Real.exp (1 / x)) := by
      funext x
      have hepos : 0 < 1 + Real.exp (1 / x) := by positivity
      field_simp [hepos.ne']
      ring
    rwa [heq]
  have hright : Tendsto f1_2 (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
    Tendsto.congr' eventually_pos_expr hright_expr
  have hleft_expr : Tendsto (fun x : ℝ => (2 + Real.exp (1 / x)) / (1 + Real.exp (1 / x)))
      (𝓝[<] (0 : ℝ)) (𝓝 (2 : ℝ)) := by
    have hExp : Tendsto (fun x : ℝ => Real.exp (1 / x)) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp tendsto_inv_left
    have hnum : Tendsto (fun x : ℝ => 2 + Real.exp (1 / x)) (𝓝[<] (0 : ℝ)) (𝓝 (2 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).add hExp
      simpa using h
    have hden : Tendsto (fun x : ℝ => 1 + Real.exp (1 / x)) (𝓝[<] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hExp
      simpa using h
    have h := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    convert h using 1
    norm_num
  have hleft : Tendsto f1_2 (𝓝[<] (0 : ℝ)) (𝓝 (2 : ℝ)) :=
    Tendsto.congr' eventually_neg_expr hleft_expr
  exact ⟨hright, hleft, by norm_num⟩

end

end awesome_exams.ma117.final.y2021_fall.p1_2

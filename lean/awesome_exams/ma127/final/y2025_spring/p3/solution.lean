module

public import awesome_exams.ma127.final.y2025_spring.p3.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p3

public section

private lemma deriv_x3 (t : ℝ) : deriv x3 t = 1 - Real.cos t := by
  unfold x3
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hsin : HasDerivAt (fun s : ℝ => Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
  have h := hid.fun_sub hsin
  exact h.deriv

private lemma deriv_y3 (t : ℝ) : deriv y3 t = Real.sin t := by
  unfold y3
  have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
  have hcos : HasDerivAt (fun s : ℝ => Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
  have h := hc.fun_sub hcos
  exact h.deriv.trans (by ring)

private lemma dyDx3_eq (t : ℝ) : dyDx3 t = Real.sin t / (1 - Real.cos t) := by
  unfold dyDx3
  rw [deriv_y3, deriv_x3]

private lemma deriv_dyDx3 (t : ℝ) (ht : 1 - Real.cos t ≠ 0) :
    deriv (fun s : ℝ => dyDx3 s) t = -1 / (1 - Real.cos t) := by
  have hfun : (fun s : ℝ => dyDx3 s) = fun s : ℝ => Real.sin s / (1 - Real.cos s) := by
    funext s
    exact dyDx3_eq s
  rw [hfun]
  have hnum : HasDerivAt (fun s : ℝ => Real.sin s) (Real.cos t) t := Real.hasDerivAt_sin t
  have hdenfun : HasDerivAt (fun s : ℝ => 1 - Real.cos s) (Real.sin t) t := by
    have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have hcos : HasDerivAt (fun s : ℝ => Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
    have h := hc.fun_sub hcos
    exact h.congr_deriv (by ring)
  have hq := hnum.fun_div hdenfun ht
  have hd := hq.deriv
  exact hd.trans (by
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    field_simp [ht]
    nlinarith)

private lemma p3_1_proof : p3_1_stmt := by
  unfold p3_1_stmt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [x3, Real.sin_pi_div_three]
  · rw [y3, Real.cos_pi_div_three]
    norm_num
  · rw [dyDx3_eq, Real.sin_pi_div_three, Real.cos_pi_div_three]
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hs3.ne']
    ring
  · intro q
    unfold tangentLine3
    rw [show x3 (Real.pi / 3) = Real.pi / 3 - Real.sqrt 3 / 2 from by
          simp [x3, Real.sin_pi_div_three],
        show y3 (Real.pi / 3) = (1 : ℝ) / 2 from by
          rw [y3, Real.cos_pi_div_three]
          norm_num,
        show dyDx3 (Real.pi / 3) = Real.sqrt 3 from by
          rw [dyDx3_eq, Real.sin_pi_div_three, Real.cos_pi_div_three]
          have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          field_simp [hs3.ne']
          ring]
    have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hpi : Real.sqrt 3 * (Real.pi / 3) = Real.pi / Real.sqrt 3 := by
      field_simp [hs3pos.ne']
      nlinarith
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith

private lemma p3_2_proof : p3_2_stmt := by
  unfold p3_2_stmt
  intro t ht
  unfold d2yDx23
  rw [deriv_dyDx3 t ht, deriv_x3]
  have hden : 1 - Real.cos t ≠ 0 := ht
  field_simp [hden]

theorem p3_1 : p3_1_stmt := p3_1_proof

theorem p3_2 : p3_2_stmt := p3_2_proof

theorem p3 : p3_stmt := ⟨p3_1, p3_2⟩

end

end awesome_exams.ma127.final.y2025_spring.p3

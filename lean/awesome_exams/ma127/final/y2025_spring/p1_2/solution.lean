module

public import awesome_exams.ma127.final.y2025_spring.p1_2.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p1_2

public section

private lemma strictAnti_of_partialX {f : ℝ × ℝ → ℝ}
    (h : ∀ p : ℝ × ℝ, partialX12 f p < 0) (y : ℝ) :
    StrictAnti (fun x : ℝ => f (x, y)) := by
  apply strictAnti_of_deriv_neg
  intro x
  have hx := h (x, y)
  simpa [partialX12] using hx

private lemma strictMono_of_partialY {f : ℝ × ℝ → ℝ}
    (h : ∀ p : ℝ × ℝ, 0 < partialY12 f p) (x : ℝ) :
    StrictMono (fun y : ℝ => f (x, y)) := by
  apply strictMono_of_deriv_pos
  intro y
  have hy := h (x, y)
  simpa [partialY12] using hy

private lemma optionC : OptionC12 := by
  intro f hf x1 y1 x2 y2 hx hy
  have hX : StrictAnti (fun x : ℝ => f (x, y1)) :=
    strictAnti_of_partialX (fun p => (hf p).1) y1
  have hY : StrictMono (fun y : ℝ => f (x2, y)) :=
    strictMono_of_partialY (fun p => (hf p).2) x2
  exact (hX hx).trans (hY hy)

private noncomputable def f0 : ℝ × ℝ → ℝ := fun p => p.2 - p.1

private lemma f0_hasSigns : HasSigns12 f0 := by
  intro p
  constructor
  · unfold partialX12 f0
    have h : HasDerivAt (fun x : ℝ => p.2 - x) (-1) p.1 := by
      simpa using (hasDerivAt_id p.1).const_sub p.2
    rw [h.deriv]
    norm_num
  · unfold partialY12 f0
    have h : HasDerivAt (fun y : ℝ => y - p.1) 1 p.2 := by
      simpa using (hasDerivAt_id p.2).sub_const p.1
    rw [h.deriv]
    norm_num

private lemma not_optionA : ¬ OptionA12 := by
  intro hA
  have h := hA f0 f0_hasSigns 0 0 1 1 (by norm_num) (by norm_num)
  simp [f0] at h

private lemma not_optionB : ¬ OptionB12 := by
  intro hB
  have h := hB f0 f0_hasSigns 0 2 1 1 (by norm_num) (by norm_num)
  simp [f0] at h
  norm_num at h

private lemma not_optionD : ¬ OptionD12 := by
  intro hD
  have h := hD f0 f0_hasSigns 1 1 0 0 (by norm_num) (by norm_num)
  simp [f0] at h

theorem p1_2 : p1_2_stmt :=
  ⟨optionC, not_optionA, not_optionB, not_optionD⟩

end

end awesome_exams.ma127.final.y2025_spring.p1_2

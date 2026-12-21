module

public import awesome_exams.ma127.final.y2019_spring.p2_5.statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p2_5

public section

private lemma hasDerivAt_sliceX (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    (x0 t0 : ℝ) :
    HasDerivAt (fun s : ℝ => f (s, x0))
      (fderiv ℝ f (t0, x0) ((1 : ℝ), (0 : ℝ))) t0 := by
  have hline : HasDerivAt (fun s : ℝ => ((s : ℝ), x0)) ((1 : ℝ), (0 : ℝ)) t0 :=
    (hasDerivAt_id t0).prodMk (hasDerivAt_const t0 x0)
  exact (hf (t0, x0)).hasFDerivAt.comp_hasDerivAt t0 hline

private lemma hasDerivAt_sliceY (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    (y0 t0 : ℝ) :
    HasDerivAt (fun s : ℝ => f (y0, s))
      (fderiv ℝ f (y0, t0) ((0 : ℝ), (1 : ℝ))) t0 := by
  have hline : HasDerivAt (fun s : ℝ => (y0, (s : ℝ))) ((0 : ℝ), (1 : ℝ)) t0 :=
    (hasDerivAt_const t0 y0).prodMk (hasDerivAt_id t0)
  exact (hf (y0, t0)).hasFDerivAt.comp_hasDerivAt t0 hline

private lemma p2_5_optionD :
    ∀ f : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 f →
      (∀ p : ℝ × ℝ, 0 < partialX2_5 f p) →
      (∀ p : ℝ × ℝ, partialY2_5 f p < 0) →
      f ((0 : ℝ), (1 : ℝ)) < f ((1 : ℝ), (0 : ℝ)) := by
  intro f hf hpx hpy
  have hdiff : Differentiable ℝ f := hf.differentiable_one
  have hmonoX : StrictMono (fun x : ℝ => f (x, (1 : ℝ))) := by
    apply strictMono_of_deriv_pos
    intro x
    have h := hasDerivAt_sliceX f hdiff 1 x
    rw [h.deriv]
    exact hpx (x, 1)
  have hantiY : StrictAnti (fun y : ℝ => f ((1 : ℝ), y)) := by
    apply strictAnti_of_deriv_neg
    intro y
    have h := hasDerivAt_sliceY f hdiff 1 y
    rw [h.deriv]
    exact hpy (1, y)
  have h1 : f ((0 : ℝ), (1 : ℝ)) < f ((1 : ℝ), (1 : ℝ)) := hmonoX zero_lt_one
  have h2 : f ((1 : ℝ), (1 : ℝ)) < f ((1 : ℝ), (0 : ℝ)) := hantiY zero_lt_one
  linarith

private lemma hasFDerivAt_linear2_5 (a b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => a * q.1 + b * q.2)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  (hasFDerivAt_fst.const_mul a).add (hasFDerivAt_snd.const_mul b)

private lemma p2_5_not_optionA :
    ∃ f : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 f ∧
      (∀ p : ℝ × ℝ, 0 < partialX2_5 f p) ∧
      (∀ p : ℝ × ℝ, partialY2_5 f p < 0) ∧
      ¬ (f ((0 : ℝ), (0 : ℝ)) > f ((1 : ℝ), (1 : ℝ))) := by
  let f : ℝ × ℝ → ℝ := fun q => (2 : ℝ) * q.1 + (-1 : ℝ) * q.2
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · dsimp [f]
    exact (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  · intro p
    unfold partialX2_5
    rw [(hasFDerivAt_linear2_5 2 (-1) p).fderiv]
    norm_num
  · intro p
    unfold partialY2_5
    rw [(hasFDerivAt_linear2_5 2 (-1) p).fderiv]
    norm_num
  · dsimp [f]
    norm_num

private lemma p2_5_not_optionB :
    ∃ f : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 f ∧
      (∀ p : ℝ × ℝ, 0 < partialX2_5 f p) ∧
      (∀ p : ℝ × ℝ, partialY2_5 f p < 0) ∧
      ¬ (f ((0 : ℝ), (0 : ℝ)) < f ((1 : ℝ), (1 : ℝ))) := by
  let f : ℝ × ℝ → ℝ := fun q => (1 : ℝ) * q.1 + (-2 : ℝ) * q.2
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · dsimp [f]
    exact (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  · intro p
    unfold partialX2_5
    rw [(hasFDerivAt_linear2_5 1 (-2) p).fderiv]
    norm_num
  · intro p
    unfold partialY2_5
    rw [(hasFDerivAt_linear2_5 1 (-2) p).fderiv]
    norm_num
  · dsimp [f]
    norm_num

theorem p2_5 : p2_5_stmt :=
  ⟨p2_5_optionD, p2_5_not_optionA, p2_5_not_optionB⟩

end

end awesome_exams.ma127.final.y2019_spring.p2_5

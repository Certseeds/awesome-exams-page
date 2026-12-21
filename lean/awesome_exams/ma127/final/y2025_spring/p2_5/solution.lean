module

public import awesome_exams.ma127.final.y2025_spring.p2_5.statement
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p2_5

open Filter
open scoped Topology

public section

private lemma fderiv_apply_fst_eq_partialX {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ g p) :
    fderiv ℝ g p (1, 0) = partialX25 g p := by
  have hg : HasFDerivAt g (fderiv ℝ g p) p := hd.hasFDerivAt
  have hcurve : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 := by
    have h1 : HasDerivAt (fun x : ℝ => x) 1 p.1 := hasDerivAt_id p.1
    have h2 : HasDerivAt (fun _ : ℝ => p.2) 0 p.1 := hasDerivAt_const p.1 p.2
    exact h1.prodMk h2
  have hcomp : HasDerivAt (fun x : ℝ => g (x, p.2)) (fderiv ℝ g p (1, 0)) p.1 := by
    have h := hg.comp_hasDerivAt p.1 hcurve
    simpa [Function.comp_def] using h
  unfold partialX25
  exact hcomp.deriv.symm

private lemma fderiv_apply_snd_eq_partialY {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ g p) :
    fderiv ℝ g p (0, 1) = partialY25 g p := by
  have hg : HasFDerivAt g (fderiv ℝ g p) p := hd.hasFDerivAt
  have hcurve : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 := by
    have h1 : HasDerivAt (fun _ : ℝ => p.1) 0 p.2 := hasDerivAt_const p.2 p.1
    have h2 : HasDerivAt (fun y : ℝ => y) 1 p.2 := hasDerivAt_id p.2
    exact h1.prodMk h2
  have hcomp : HasDerivAt (fun y : ℝ => g (p.1, y)) (fderiv ℝ g p (0, 1)) p.2 := by
    have h := hg.comp_hasDerivAt p.2 hcurve
    simpa [Function.comp_def] using h
  unfold partialY25
  exact hcomp.deriv.symm

private lemma fderiv_F1_apply {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (fderiv ℝ u) p) :
    fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ u q ((1 : ℝ), (0 : ℝ))) p ((0 : ℝ), (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ u) p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
  have h := fderiv_clm_apply (𝕜 := ℝ)
    (c := fderiv ℝ u) (u := fun _ : ℝ × ℝ => ((1 : ℝ), (0 : ℝ))) hd
    (differentiableAt_const ((1 : ℝ), (0 : ℝ)))
  rw [h]
  simp [fderiv_const_apply, ContinuousLinearMap.flip_apply]

private lemma fderiv_F2_apply {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (fderiv ℝ u) p) :
    fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ u q ((0 : ℝ), (1 : ℝ))) p ((1 : ℝ), (0 : ℝ)) =
      fderiv ℝ (fderiv ℝ u) p ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
  have h := fderiv_clm_apply (𝕜 := ℝ)
    (c := fderiv ℝ u) (u := fun _ : ℝ × ℝ => ((0 : ℝ), (1 : ℝ))) hd
    (differentiableAt_const ((0 : ℝ), (1 : ℝ)))
  rw [h]
  simp [fderiv_const_apply, ContinuousLinearMap.flip_apply]

private lemma diff_P25 (a : ℝ) : DifferentiableAt ℝ (P25 a) ((0 : ℝ), (1 : ℝ)) := by
  unfold P25
  have hnum : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1 + a * p.2) ((0 : ℝ), (1 : ℝ)) := by
    fun_prop
  have hden : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) ((0 : ℝ), (1 : ℝ)) := by
    fun_prop
  have hnonzero : (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
    norm_num
  have hinv : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((p.1 + p.2) ^ 2)⁻¹) ((0 : ℝ), (1 : ℝ)) :=
    hden.fun_inv hnonzero
  have hmul := hnum.fun_mul hinv
  simpa [div_eq_mul_inv] using hmul

private lemma diff_Q25 : DifferentiableAt ℝ Q25 ((0 : ℝ), (1 : ℝ)) := by
  unfold Q25
  have hnum : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.2) ((0 : ℝ), (1 : ℝ)) := by
    fun_prop
  have hden : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) ((0 : ℝ), (1 : ℝ)) := by
    fun_prop
  have hnonzero : (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
    norm_num
  have hinv : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((p.1 + p.2) ^ 2)⁻¹) ((0 : ℝ), (1 : ℝ)) :=
    hden.fun_inv hnonzero
  have hmul := hnum.fun_mul hinv
  simpa [div_eq_mul_inv] using hmul

private lemma deriv_P25_y (a : ℝ) :
    partialY25 (P25 a) ((0 : ℝ), (1 : ℝ)) = -a := by
  unfold partialY25
  change deriv (fun y : ℝ => P25 a ((0 : ℝ), y)) (1 : ℝ) = -a
  have hnum : HasDerivAt (fun y : ℝ => (0 : ℝ) + a * y) a 1 := by
    have h : HasDerivAt (fun y : ℝ => a * y) a 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul a
    simpa using h.const_add 0
  have hden2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + y) ^ 2) (2 * 1) 1 := by
    have h1 : HasDerivAt (fun y : ℝ => (0 : ℝ) + y) 1 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_add 0
    have h := h1.pow 2
    convert h using 1
    norm_num
  have hq := hnum.fun_div hden2 (by norm_num : ((0 : ℝ) + (1 : ℝ)) ^ 2 ≠ 0)
  have hfun : (fun y : ℝ => P25 a ((0 : ℝ), y)) =
      fun y : ℝ => ((0 : ℝ) + a * y) / ((0 : ℝ) + y) ^ 2 := by
    funext y
    simp [P25]
  rw [hfun]
  have hd := hq.deriv
  convert hd using 1
  ring

private lemma deriv_Q25_x :
    partialX25 Q25 ((0 : ℝ), (1 : ℝ)) = -2 := by
  unfold partialX25
  change deriv (fun x : ℝ => Q25 (x, (1 : ℝ))) (0 : ℝ) = -2
  have hnum : HasDerivAt (fun x : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
  have hden2 : HasDerivAt (fun x : ℝ => (x + (1 : ℝ)) ^ 2) 2 0 := by
    have h1 : HasDerivAt (fun x : ℝ => x + (1 : ℝ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).add_const 1
    have h := h1.pow 2
    convert h using 1
    norm_num
  have hq := hnum.fun_div hden2 (by norm_num : ((0 : ℝ) + (1 : ℝ)) ^ 2 ≠ 0)
  have hfun : (fun x : ℝ => Q25 (x, (1 : ℝ))) =
      fun x : ℝ => (1 : ℝ) / (x + (1 : ℝ)) ^ 2 := by
    funext x
    simp [Q25]
  rw [hfun]
  have hd := hq.deriv
  convert hd using 1
  norm_num

private noncomputable def U25 (p : ℝ × ℝ) : ℝ :=
  Real.log (p.1 + p.2) + p.1 / (p.1 + p.2)

private lemma contDiffOn_U25 : ContDiffOn ℝ 2 U25 domain25 := by
  unfold U25
  have hlin : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => p.1 + p.2) domain25 := by
    have h := (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := (2 : WithTop ℕ∞))).add
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := (2 : WithTop ℕ∞)))
    simpa using h.contDiffOn
  have hfst : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => p.1) domain25 := by
    have h := contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := (2 : WithTop ℕ∞))
    simpa using h.contDiffOn
  have hlog : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Real.log (p.1 + p.2)) domain25 :=
    hlin.log (fun p hp => hp)
  have hdiv : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => p.1 / (p.1 + p.2)) domain25 :=
    hfst.div hlin (fun p hp => hp)
  exact hlog.add hdiv

private lemma partialX_U25 (p : ℝ × ℝ) (hp : p ∈ domain25) :
    partialX25 U25 p = P25 2 p := by
  unfold partialX25 U25 P25
  change deriv (fun x : ℝ => Real.log (x + p.2) + x / (x + p.2)) p.1 =
    (p.1 + 2 * p.2) / (p.1 + p.2) ^ 2
  have harg : HasDerivAt (fun x : ℝ => x + p.2) 1 p.1 := by
    simpa using (hasDerivAt_id (p.1 : ℝ)).add_const p.2
  have hne : p.1 + p.2 ≠ 0 := hp
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x + p.2)) (1 / (p.1 + p.2)) p.1 := by
    have h := harg.log hne
    convert h using 1
  have hnum : HasDerivAt (fun x : ℝ => x) 1 p.1 := hasDerivAt_id p.1
  have hden : HasDerivAt (fun x : ℝ => x + p.2) 1 p.1 := harg
  have hq : HasDerivAt (fun x : ℝ => x / (x + p.2)) (p.2 / (p.1 + p.2) ^ 2) p.1 := by
    have h := hnum.fun_div hden hne
    convert h using 1
    field_simp [hne]
    ring
  have hsum := hlog.fun_add hq
  have hd := hsum.deriv
  convert hd using 1
  field_simp [hne]
  ring

private lemma partialY_U25 (p : ℝ × ℝ) (hp : p ∈ domain25) :
    partialY25 U25 p = Q25 p := by
  unfold partialY25 U25 Q25
  change deriv (fun y : ℝ => Real.log (p.1 + y) + p.1 / (p.1 + y)) p.2 =
    p.2 / (p.1 + p.2) ^ 2
  have harg : HasDerivAt (fun y : ℝ => p.1 + y) 1 p.2 := by
    simpa using (hasDerivAt_id (p.2 : ℝ)).const_add p.1
  have hne : p.1 + p.2 ≠ 0 := hp
  have hlog : HasDerivAt (fun y : ℝ => Real.log (p.1 + y)) (1 / (p.1 + p.2)) p.2 := by
    have h := harg.log hne
    convert h using 1
  have hnum : HasDerivAt (fun _ : ℝ => p.1) 0 p.2 := hasDerivAt_const p.2 p.1
  have hden : HasDerivAt (fun y : ℝ => p.1 + y) 1 p.2 := harg
  have hq : HasDerivAt (fun y : ℝ => p.1 / (p.1 + y)) (-p.1 / (p.1 + p.2) ^ 2) p.2 := by
    have h := hnum.fun_div hden hne
    convert h using 1
    field_simp [hne]
    ring
  have hsum := hlog.fun_add hq
  have hd := hsum.deriv
  convert hd using 1
  field_simp [hne]
  ring

theorem p2_5 : p2_5_stmt := by
  intro a
  constructor
  · intro h
    rcases h with ⟨u, huC, hpart⟩
    let p0 : ℝ × ℝ := ((0 : ℝ), (1 : ℝ))
    have hp0 : p0 ∈ domain25 := by simp [domain25, p0]
    have hopen : IsOpen domain25 := by
      have hcont : Continuous (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
      have hset : domain25 = (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' ({(0 : ℝ)}ᶜ) := by
        ext p
        simp [domain25]
      rw [hset]
      exact isOpen_ne.preimage hcont
    have hcontDiff : ContDiffAt ℝ 2 u p0 := huC.contDiffAt (hopen.mem_nhds hp0)
    have hsymm : fderiv ℝ (fderiv ℝ u) p0 ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ u) p0 ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
      (hcontDiff.isSymmSndFDerivAt (n := 2) (by simp)).eq
        ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
    have hc_diff : DifferentiableAt ℝ (fderiv ℝ u) p0 :=
      (hcontDiff.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have heq1 : (fun q : ℝ × ℝ => fderiv ℝ u q ((1 : ℝ), (0 : ℝ))) =ᶠ[𝓝 p0] P25 a := by
      filter_upwards [hopen.mem_nhds hp0] with q hq
      have huq : DifferentiableAt ℝ u q :=
        (huC.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by norm_num)
      rw [fderiv_apply_fst_eq_partialX huq]
      exact (hpart q hq).1
    have heq2 : (fun q : ℝ × ℝ => fderiv ℝ u q ((0 : ℝ), (1 : ℝ))) =ᶠ[𝓝 p0] Q25 := by
      filter_upwards [hopen.mem_nhds hp0] with q hq
      have huq : DifferentiableAt ℝ u q :=
        (huC.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by norm_num)
      rw [fderiv_apply_snd_eq_partialY huq]
      exact (hpart q hq).2
    have hPeq : fderiv ℝ (P25 a) p0 ((0 : ℝ), (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ u) p0 ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
      rw [← heq1.fderiv_eq]
      exact fderiv_F1_apply hc_diff
    have hQeq : fderiv ℝ Q25 p0 ((1 : ℝ), (0 : ℝ)) =
        fderiv ℝ (fderiv ℝ u) p0 ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
      rw [← heq2.fderiv_eq]
      exact fderiv_F2_apply hc_diff
    have hmixed : fderiv ℝ (P25 a) p0 ((0 : ℝ), (1 : ℝ)) =
        fderiv ℝ Q25 p0 ((1 : ℝ), (0 : ℝ)) := by
      exact hPeq.trans (hsymm.symm.trans hQeq.symm)
    have hP : fderiv ℝ (P25 a) p0 ((0 : ℝ), (1 : ℝ)) =
        partialY25 (P25 a) p0 := fderiv_apply_snd_eq_partialY (diff_P25 a)
    have hQ : fderiv ℝ Q25 p0 ((1 : ℝ), (0 : ℝ)) =
        partialX25 Q25 p0 := fderiv_apply_fst_eq_partialX diff_Q25
    rw [hP, hQ, deriv_P25_y a, deriv_Q25_x] at hmixed
    linarith
  · intro ha
    rw [ha]
    unfold IsTotalDifferential25
    refine ⟨U25, contDiffOn_U25, ?_⟩
    intro p hp
    exact ⟨partialX_U25 p hp, partialY_U25 p hp⟩

end

end awesome_exams.ma127.final.y2025_spring.p2_5

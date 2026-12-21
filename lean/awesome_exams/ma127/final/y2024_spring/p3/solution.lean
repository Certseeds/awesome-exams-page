module

public import awesome_exams.ma127.final.y2024_spring.p3.statement

import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p3

open Filter

public section

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ t, g t = f t) (hder : f' = g') :
    HasDerivAt g g' x :=
  (h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)).congr_deriv hder

private lemma hasDerivAt_F3_x (z : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hz : DifferentiableAt ℝ z p) :
    HasDerivAt (fun s : ℝ => F3 s p.2 (z (s, p.2)))
      ((1 - (z p) ^ 2) + (1 - 2 * p.1 * z p) * partialX3 z p) p.1 := by
  have hslice : DifferentiableAt ℝ (fun s : ℝ => z (s, p.2)) p.1 := by
    have hg : DifferentiableAt ℝ (fun s : ℝ => (s, p.2)) p.1 := by fun_prop
    exact hz.comp p.1 hg
  have hZ : HasDerivAt (fun s : ℝ => z (s, p.2)) (partialX3 z p) p.1 := by
    simpa [partialX3] using hslice.hasDerivAt
  have hid : HasDerivAt (fun s : ℝ => s) 1 p.1 := hasDerivAt_id' p.1
  have hconst : HasDerivAt (fun _ : ℝ => 3 - p.2) 0 p.1 := hasDerivAt_const p.1 _
  have hZ2 : HasDerivAt (fun s : ℝ => (z (s, p.2)) ^ 2)
      (2 * z p * partialX3 z p) p.1 := by
    refine hasDerivAt_congr (hZ.pow 2) ?_ ?_
    · intro s
      simp [Pi.pow_apply]
    · norm_num
  have hprod : HasDerivAt (fun s : ℝ => s * (z (s, p.2)) ^ 2)
      ((z p) ^ 2 + p.1 * (2 * z p * partialX3 z p)) p.1 := by
    refine hasDerivAt_congr (hid.mul hZ2) ?_ ?_
    · intro s
      simp [Pi.mul_apply]
    · ring
  have hbase : HasDerivAt
      ((fun s : ℝ => s) + (fun s : ℝ => z (s, p.2)) + fun _ : ℝ => 3 - p.2)
      (1 + partialX3 z p + 0) p.1 := by
    refine hasDerivAt_congr ((hid.add hZ).add hconst) ?_ (by ring)
    intro s
    simp only [Pi.add_apply]
  have htot : HasDerivAt
      ((((fun s : ℝ => s) + (fun s : ℝ => z (s, p.2))) + fun _ : ℝ => 3 - p.2) -
        fun s : ℝ => s * (z (s, p.2)) ^ 2)
      (1 + partialX3 z p - ((z p) ^ 2 + p.1 * (2 * z p * partialX3 z p))) p.1 := by
    refine hasDerivAt_congr (hbase.sub hprod) ?_ (by ring)
    intro s
    simp only [Pi.sub_apply, Pi.add_apply]
  refine hasDerivAt_congr htot ?_ ?_
  · intro s
    simp only [Pi.sub_apply, Pi.add_apply]
    unfold F3
    ring
  · ring

private lemma hasDerivAt_F3_y (z : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hz : DifferentiableAt ℝ z p) :
    HasDerivAt (fun s : ℝ => F3 p.1 s (z (p.1, s)))
      (-1 + (1 - 2 * p.1 * z p) * partialY3 z p) p.2 := by
  have hslice : DifferentiableAt ℝ (fun s : ℝ => z (p.1, s)) p.2 := by
    have hg : DifferentiableAt ℝ (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
    exact hz.comp p.2 hg
  have hZ : HasDerivAt (fun s : ℝ => z (p.1, s)) (partialY3 z p) p.2 := by
    simpa [partialY3] using hslice.hasDerivAt
  have hid : HasDerivAt (fun s : ℝ => s) 1 p.2 := hasDerivAt_id' p.2
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) p.2 := by
    refine hasDerivAt_congr hid.neg ?_ (by ring)
    intro s
    simp only [Pi.neg_apply]
  have hconst : HasDerivAt (fun _ : ℝ => p.1 + 3) 0 p.2 := hasDerivAt_const p.2 _
  have hZ2 : HasDerivAt (fun s : ℝ => (z (p.1, s)) ^ 2)
      (2 * z p * partialY3 z p) p.2 := by
    refine hasDerivAt_congr (hZ.pow 2) ?_ ?_
    · intro s
      simp [Pi.pow_apply]
    · norm_num
  have hprod : HasDerivAt (fun s : ℝ => p.1 * (z (p.1, s)) ^ 2)
      (p.1 * (2 * z p * partialY3 z p)) p.2 := by
    refine hasDerivAt_congr (hZ2.const_mul p.1) ?_ ?_
    · intro s
      rfl
    · ring
  have hbase : HasDerivAt
      ((fun _ : ℝ => p.1 + 3) + (fun s : ℝ => -s) + (fun s : ℝ => z (p.1, s)))
      (0 + (-1) + partialY3 z p) p.2 := by
    refine hasDerivAt_congr ((hconst.add hneg).add hZ) ?_ (by ring)
    intro s
    simp only [Pi.add_apply]
  have htot : HasDerivAt
      ((((fun _ : ℝ => p.1 + 3) + (fun s : ℝ => -s)) +
          fun s : ℝ => z (p.1, s)) - fun s : ℝ => p.1 * (z (p.1, s)) ^ 2)
      (0 + (-1) + partialY3 z p - p.1 * (2 * z p * partialY3 z p)) p.2 := by
    refine hasDerivAt_congr (hbase.sub hprod) ?_ (by ring)
    intro s
    simp only [Pi.sub_apply, Pi.add_apply]
  refine hasDerivAt_congr htot ?_ ?_
  · intro s
    simp only [Pi.sub_apply, Pi.add_apply]
    unfold F3
    ring
  · ring

private lemma deriv_F3_slice_x_zero (z : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    (hzero_near : ∀ᶠ r in nhds q, F3 r.1 r.2 (z r) = 0) :
    deriv (fun s : ℝ => F3 s q.2 (z (s, q.2))) q.1 = 0 := by
  have hcont : ContinuousAt (fun s : ℝ => (s, q.2)) q.1 := by fun_prop
  have hmap : Tendsto (fun s : ℝ => (s, q.2)) (nhds q.1) (nhds q) := by
    have h := hcont.tendsto
    simpa using h
  have hev : ∀ᶠ s in nhds q.1, F3 s q.2 (z (s, q.2)) = 0 :=
    hmap.eventually hzero_near
  have h0 : deriv (fun s : ℝ => F3 s q.2 (z (s, q.2))) q.1 =
      deriv (fun _ : ℝ => (0 : ℝ)) q.1 := Filter.EventuallyEq.deriv_eq hev
  simpa using h0

private lemma deriv_F3_slice_y_zero (z : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    (hzero_near : ∀ᶠ r in nhds q, F3 r.1 r.2 (z r) = 0) :
    deriv (fun s : ℝ => F3 q.1 s (z (q.1, s))) q.2 = 0 := by
  have hcont : ContinuousAt (fun s : ℝ => (q.1, s)) q.2 := by fun_prop
  have hmap : Tendsto (fun s : ℝ => (q.1, s)) (nhds q.2) (nhds q) := by
    have h := hcont.tendsto
    simpa using h
  have hev : ∀ᶠ s in nhds q.2, F3 q.1 s (z (q.1, s)) = 0 :=
    hmap.eventually hzero_near
  have h0 : deriv (fun s : ℝ => F3 q.1 s (z (q.1, s))) q.2 =
      deriv (fun _ : ℝ => (0 : ℝ)) q.2 := Filter.EventuallyEq.deriv_eq hev
  simpa using h0

private lemma partialX_formula_at (z : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    (hz : DifferentiableAt ℝ z q)
    (hzero_near : ∀ᶠ r in nhds q, F3 r.1 r.2 (z r) = 0)
    (hden : 1 - 2 * q.1 * z q ≠ 0) :
    partialX3 z q = (z q ^ 2 - 1) / (1 - 2 * q.1 * z q) := by
  have hzero_deriv := deriv_F3_slice_x_zero z q hzero_near
  have hform := (hasDerivAt_F3_x z q hz).deriv
  have heq : (1 - (z q) ^ 2) + (1 - 2 * q.1 * z q) * partialX3 z q = 0 := by
    rw [← hform]
    exact hzero_deriv
  rw [eq_div_iff hden]
  linarith

private lemma partialY_formula_at (z : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    (hz : DifferentiableAt ℝ z q)
    (hzero_near : ∀ᶠ r in nhds q, F3 r.1 r.2 (z r) = 0)
    (hden : 1 - 2 * q.1 * z q ≠ 0) :
    partialY3 z q = 1 / (1 - 2 * q.1 * z q) := by
  have hzero_deriv := deriv_F3_slice_y_zero z q hzero_near
  have hform := (hasDerivAt_F3_y z q hz).deriv
  have heq : -1 + (1 - 2 * q.1 * z q) * partialY3 z q = 0 := by
    rw [← hform]
    exact hzero_deriv
  rw [eq_div_iff hden]
  linarith

theorem p3 : p3_stmt := by
  intro z p hzero hC hden
  have hCev : ∀ᶠ q in nhds p, ContDiffAt ℝ 2 z q :=
    hC.eventually (by norm_num)
  have hzDiffEv : ∀ᶠ q in nhds p, DifferentiableAt ℝ z q :=
    hCev.mono fun q hq => hq.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hdenEv : ∀ᶠ q in nhds p, 1 - 2 * q.1 * z q ≠ 0 := by
    have hcont : ContinuousAt (fun q : ℝ × ℝ => 1 - 2 * q.1 * z q) p := by
      have hzc : ContinuousAt z p := hC.continuousAt
      fun_prop
    exact hcont.eventually_ne hden
  have hcomb : ∀ᶠ q in nhds p,
      (F3 q.1 q.2 (z q) = 0) ∧ DifferentiableAt ℝ z q ∧ (1 - 2 * q.1 * z q ≠ 0) :=
    hzero.and (hzDiffEv.and hdenEv)
  rw [eventually_nhds_iff] at hcomb
  obtain ⟨U, hUall, hUopen, hpU⟩ := hcomb
  have hFzero_U : ∀ q ∈ U, F3 q.1 q.2 (z q) = 0 := fun q hq => (hUall q hq).1
  have hzdiff_U : ∀ q ∈ U, DifferentiableAt ℝ z q := fun q hq => (hUall q hq).2.1
  have hden_U : ∀ q ∈ U, 1 - 2 * q.1 * z q ≠ 0 := fun q hq => (hUall q hq).2.2
  have hzero_near_U : ∀ q ∈ U, ∀ᶠ r in nhds q, F3 r.1 r.2 (z r) = 0 := by
    intro q hq
    have hqU : U ∈ nhds q := hUopen.mem_nhds hq
    filter_upwards [hqU] with r hr
    exact hFzero_U r hr
  have hx0 : partialX3 z p = (z p ^ 2 - 1) / (1 - 2 * p.1 * z p) :=
    partialX_formula_at z p (hzdiff_U p hpU) (hzero_near_U p hpU) hden
  have hy0 : partialY3 z p = 1 / (1 - 2 * p.1 * z p) :=
    partialY_formula_at z p (hzdiff_U p hpU) (hzero_near_U p hpU) hden
  refine ⟨hx0, hy0, ?_⟩
  unfold partialXY3
  -- eventual expression for partialX3 along the vertical line
  have hmap : Tendsto (fun s : ℝ => (p.1, s)) (nhds p.2) (nhds p) := by
    have hcont : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
    have h := hcont.tendsto
    simpa using h
  have hevU : ∀ᶠ s in nhds p.2, (p.1, s) ∈ U :=
    hmap.eventually (hUopen.mem_nhds hpU)
  have hEq_event : (fun s : ℝ => partialX3 z (p.1, s)) =ᶠ[nhds p.2]
      (fun s : ℝ => (z (p.1, s) ^ 2 - 1) / (1 - 2 * p.1 * z (p.1, s))) := by
    filter_upwards [hevU] with s hs
    exact partialX_formula_at z (p.1, s) (hzdiff_U _ hs) (hzero_near_U _ hs) (hden_U _ hs)
  have hderiv_eq : deriv (fun s : ℝ => partialX3 z (p.1, s)) p.2 =
      deriv (fun s : ℝ => (z (p.1, s) ^ 2 - 1) /
        (1 - 2 * p.1 * z (p.1, s))) p.2 := Filter.EventuallyEq.deriv_eq hEq_event
  rw [hderiv_eq]
  -- compute derivative of the rational expression
  have hsliceY : DifferentiableAt ℝ (fun s : ℝ => z (p.1, s)) p.2 := by
    have hg : DifferentiableAt ℝ (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
    exact (hzdiff_U p hpU).comp p.2 hg
  have hZ : HasDerivAt (fun s : ℝ => z (p.1, s)) (partialY3 z p) p.2 := by
    simpa [partialY3] using hsliceY.hasDerivAt
  have hZ2 : HasDerivAt (fun s : ℝ => (z (p.1, s)) ^ 2)
      (2 * z p * partialY3 z p) p.2 := by
    refine hasDerivAt_congr (hZ.pow 2) ?_ ?_
    · intro s
      simp [Pi.pow_apply]
    · norm_num
  have hnum : HasDerivAt (fun s : ℝ => (z (p.1, s)) ^ 2 - 1)
      (2 * z p * partialY3 z p) p.2 := hZ2.sub_const 1
  have hmul : HasDerivAt (fun s : ℝ => (2 * p.1) * z (p.1, s))
      ((2 * p.1) * partialY3 z p) p.2 := hZ.const_mul (2 * p.1)
  have hdenfun : HasDerivAt (fun s : ℝ => 1 - 2 * p.1 * z (p.1, s))
      (-(2 * p.1 * partialY3 z p)) p.2 := by
    have h := (hasDerivAt_const p.2 (1 : ℝ)).sub hmul
    refine hasDerivAt_congr h ?_ (by ring)
    intro s
    simp only [Pi.sub_apply]
  have hden_p : 1 - 2 * p.1 * z (p.1, p.2) ≠ 0 := by
    simpa using hden
  have hquot : HasDerivAt
      (fun s : ℝ => (z (p.1, s) ^ 2 - 1) / (1 - 2 * p.1 * z (p.1, s)))
      (((2 * z p * partialY3 z p) * (1 - 2 * p.1 * z (p.1, p.2)) -
        ((z (p.1, p.2)) ^ 2 - 1) * (-(2 * p.1 * partialY3 z p))) /
          (1 - 2 * p.1 * z (p.1, p.2)) ^ 2) p.2 := by
    refine hasDerivAt_congr (hnum.div hdenfun hden_p) ?_ ?_
    · intro s
      simp only [Pi.div_apply]
    · ring_nf
  rw [hquot.deriv]
  -- simplify numerator/denominator to the answer
  have hFp : F3 p.1 p.2 (z p) = 0 := hFzero_U p hpU
  have hFp' : p.1 - p.2 + z p + 3 - p.1 * z p ^ 2 = 0 := by
    simpa [F3] using hFp
  have hzyD : partialY3 z p * (1 - 2 * p.1 * z p) = 1 := by
    rw [hy0]
    field_simp [hden]
  have hzp : z (p.1, p.2) = z p := rfl
  rw [hzp]
  change ((2 * z p * partialY3 z p) * (1 - 2 * p.1 * z p) -
      ((z p) ^ 2 - 1) * (-(2 * p.1 * partialY3 z p))) /
        (1 - 2 * p.1 * z p) ^ 2 =
    2 * (p.2 - 2 * p.1 - 3) / (1 - 2 * p.1 * z p) ^ 3
  rw [div_eq_div_iff (pow_ne_zero 2 hden) (pow_ne_zero 3 hden)]
  have hp2 : p.2 = p.1 + z p + 3 - p.1 * z p ^ 2 := by linarith
  have hND : ((2 * z p * partialY3 z p) * (1 - 2 * p.1 * z p) -
      ((z p) ^ 2 - 1) * (-(2 * p.1 * partialY3 z p))) *
      (1 - 2 * p.1 * z p) = 2 * (p.2 - 2 * p.1 - 3) := by
    calc ((2 * z p * partialY3 z p) * (1 - 2 * p.1 * z p) -
          ((z p) ^ 2 - 1) * (-(2 * p.1 * partialY3 z p))) *
          (1 - 2 * p.1 * z p)
        = 2 * z p * (partialY3 z p * (1 - 2 * p.1 * z p)) *
              (1 - 2 * p.1 * z p) +
            2 * p.1 * ((z p) ^ 2 - 1) *
              (partialY3 z p * (1 - 2 * p.1 * z p)) := by ring
      _ = 2 * z p * 1 * (1 - 2 * p.1 * z p) + 2 * p.1 * ((z p) ^ 2 - 1) * 1 := by
            rw [hzyD]
      _ = 2 * (p.2 - 2 * p.1 - 3) := by rw [hp2]; ring
  calc ((2 * z p * partialY3 z p) * (1 - 2 * p.1 * z p) -
        ((z p) ^ 2 - 1) * (-(2 * p.1 * partialY3 z p))) *
        (1 - 2 * p.1 * z p) ^ 3
      = (((2 * z p * partialY3 z p) * (1 - 2 * p.1 * z p) -
          ((z p) ^ 2 - 1) * (-(2 * p.1 * partialY3 z p))) *
          (1 - 2 * p.1 * z p)) * (1 - 2 * p.1 * z p) ^ 2 := by ring
    _ = (2 * (p.2 - 2 * p.1 - 3)) * (1 - 2 * p.1 * z p) ^ 2 := by rw [hND]

end

end awesome_exams.ma127.final.y2024_spring.p3

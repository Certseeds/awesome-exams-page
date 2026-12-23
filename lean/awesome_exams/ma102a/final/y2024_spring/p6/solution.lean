module

public import awesome_exams.ma102a.final.y2024_spring.p6.statement
import Mathlib.MeasureTheory.Integral.Average

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.final.y2024_spring.p6

open MeasureTheory Filter Set
open scoped Topology

public section

/-- 第 6 题：由 Gauss 公式（散度体积积分为零）与积分平均值定理，存在
$x_0\in\overline\Omega$ 使散度等于 $f(x_0)-M(f)$。 -/
theorem p6 : p6_stmt := by
  intro Ω S P Q R f hP hQ hR hf hgauss hflux
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by simp
  have hPcont : Continuous (fun x : Point3 => partialDeriv P 0 x) := by
    have h := hP.continuous_fderiv_apply hn
    have hcomp : Continuous (fun x : Point3 => (x, basisVec 0)) := by fun_prop
    simpa [partialDeriv, Function.comp_def] using h.comp hcomp
  have hQcont : Continuous (fun x : Point3 => partialDeriv Q 1 x) := by
    have h := hQ.continuous_fderiv_apply hn
    have hcomp : Continuous (fun x : Point3 => (x, basisVec 1)) := by fun_prop
    simpa [partialDeriv, Function.comp_def] using h.comp hcomp
  have hRcont : Continuous (fun x : Point3 => partialDeriv R 2 x) := by
    have h := hR.continuous_fderiv_apply hn
    have hcomp : Continuous (fun x : Point3 => (x, basisVec 2)) := by fun_prop
    simpa [partialDeriv, Function.comp_def] using h.comp hcomp
  have hdivcont : Continuous (divergence P Q R) :=
    (hPcont.add hQcont).add hRcont
  let g : Point3 → ℝ := fun x => divergence P Q R x - f x
  have hgcont : Continuous g := hdivcont.sub hf
  have hIntClosure : IntegrableOn g (closure Ω.carrier) (volume : Measure Point3) :=
    hgcont.continuousOn.mono (subset_univ _) |>.integrableOn_compact Ω.closureCompact
  have hIntOn : IntegrableOn g Ω.carrier (volume : Measure Point3) :=
    hIntClosure.mono_set subset_closure
  obtain ⟨x0, hx0mem, havg⟩ :=
    MeasureTheory.exists_eq_setAverage (s := Ω.carrier) (μ := (volume : Measure Point3))
      (f := g) Ω.isConnected hgcont.continuousOn hIntOn
      (ne_of_lt Ω.volumeFinite) (ne_of_gt Ω.volumePos)
  have hdivInt : IntegrableOn (divergence P Q R) Ω.carrier (volume : Measure Point3) :=
    (hdivcont.continuousOn.mono (subset_univ _) |>.integrableOn_compact Ω.closureCompact).mono_set
      subset_closure
  have hfInt : IntegrableOn f Ω.carrier (volume : Measure Point3) :=
    (hf.continuousOn.mono (subset_univ _) |>.integrableOn_compact Ω.closureCompact).mono_set
      subset_closure
  have hintg : ∫ x in Ω.carrier, g x = -∫ x in Ω.carrier, f x := by
    have hsub := MeasureTheory.integral_sub hdivInt hfInt
    have hg_eq : (∫ x in Ω.carrier, g x) =
        (∫ x in Ω.carrier, divergence P Q R x) - ∫ x in Ω.carrier, f x := by
      simpa [g] using hsub
    have hflux' : (∫ x in Ω.carrier, divergence P Q R x) = 0 := by
      rw [← hgauss.gauss, hflux]
    rw [hg_eq, hflux']
    ring
  have havg_eq : (⨍ x in Ω.carrier, g x ∂(volume : Measure Point3)) =
      - meanValue Ω f := by
    rw [MeasureTheory.setAverage_eq (volume : Measure Point3) g Ω.carrier]
    rw [hintg]
    simp only [smul_eq_mul, meanValue]
    ring
  have hxeq : divergence P Q R x0 - f x0 = - meanValue Ω f := by
    have h := havg
    rw [havg_eq] at h
    simpa [g] using h
  refine ⟨x0, subset_closure hx0mem, ?_⟩
  linarith

end

end awesome_exams.ma102a.final.y2024_spring.p6

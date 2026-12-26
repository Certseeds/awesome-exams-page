module

public import awesome_exams.ma101a.final.y2025_fall.p6.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Lemma
import Aesop.Main

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2025_fall.p6

open Set MeasureTheory

public section

/-- 反函数在 $[1,3]$ 上也是严格单调的。 -/
private lemma inverse_strictMonoOn {f g : ℝ → ℝ}
    (hfmono : StrictMonoOn f (Set.Icc (1 : ℝ) 3))
    (hinv : IsInverseOn f g) : StrictMonoOn g (Set.Icc (1 : ℝ) 3) := by
  rcases hinv with ⟨_hfmaps, hgmaps, _hgf, hfg⟩
  intro x hx y hy hxy
  have hgx : g x ∈ Set.Icc (1 : ℝ) 3 := hgmaps hx
  have hgy : g y ∈ Set.Icc (1 : ℝ) 3 := hgmaps hy
  have hfx : f (g x) = x := hfg x hx
  have hfy : f (g y) = y := hfg y hy
  rcases lt_trichotomy (g x) (g y) with h | h | h
  · exact h
  · exfalso
    have hxy_eq : x = y := by rw [← hfx, ← hfy, h]
    exact (ne_of_lt hxy) hxy_eq
  · exfalso
    have hlt : f (g y) < f (g x) := hfmono hgy hgx h
    rw [hfy, hfx] at hlt
    linarith

/-- 第 6(1) 题：由 $f$ 严格递增、$g$ 为反函数，$f(x)$ 与 $g(x)$ 在 $x$ 异侧或至少一个等于 $x$。 -/
theorem p6_1 : p6_1_stmt := by
  intro f g hfmono hf1 hf3 hinv hfint hgint x hx
  rcases hinv with ⟨_hfmaps, hgmaps, _hgf, hfg⟩
  have hgx : g x ∈ Set.Icc (1 : ℝ) 3 := hgmaps hx
  have hfgx : f (g x) = x := hfg x hx
  have hiff : f x ≤ x ↔ x ≤ g x := by
    constructor
    · intro h
      have hle : f x ≤ f (g x) := by
        rw [hfgx]
        exact h
      exact (hfmono.le_iff_le hx hgx).mp hle
    · intro h
      have hle : f x ≤ f (g x) := (hfmono.le_iff_le hx hgx).mpr h
      rwa [hfgx] at hle
  rcases lt_trichotomy (f x) x with hlt | heq | hgt
  · have hxle : x ≤ g x := hiff.mp hlt.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rw [heq, sub_self, zero_mul]
  · have hnot : ¬ x ≤ g x := fun h => (not_lt_of_ge (hiff.mpr h)) hgt
    have hglt : g x < x := lt_of_not_ge hnot
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- 第 6(2) 题：对 $f-1$ 使用层饼公式，把 $\int_1^3 f$ 化为
$\int_1^3 (3-g)$，从而得到 $\int f+\int g=8$。 -/
theorem p6_2 : p6_2_stmt := by
  intro f g hfmono hf1 hf3 hinv hfint hgint
  rcases hinv with ⟨hfmaps, hgmaps, hgf, hfg⟩
  have hgmono : StrictMonoOn g (Set.Icc (1 : ℝ) 3) :=
    inverse_strictMonoOn hfmono ⟨hfmaps, hgmaps, hgf, hfg⟩
  have hf_mono : MonotoneOn f (Set.Icc (1 : ℝ) 3) := hfmono.monotoneOn
  have hg_mono : MonotoneOn g (Set.Icc (1 : ℝ) 3) := hgmono.monotoneOn
  have hle13 : (1 : ℝ) ≤ 3 := by norm_num
  have hfIcc : IntegrableOn f (Set.Icc (1 : ℝ) 3) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle13).mp hfint
  have hgIcc : IntegrableOn g (Set.Icc (1 : ℝ) 3) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle13).mp hgint
  have hf_ge_one : ∀ x ∈ Set.Icc (1 : ℝ) 3, 1 ≤ f x := by
    intro x hx
    have hx1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 3 := by constructor <;> norm_num
    have h := hf_mono hx1 hx hx.1
    simpa [hf1] using h
  have hf_le_three : ∀ x ∈ Set.Icc (1 : ℝ) 3, f x ≤ 3 := by
    intro x hx
    have hx3 : (3 : ℝ) ∈ Set.Icc (1 : ℝ) 3 := by constructor <;> norm_num
    have h := hf_mono hx hx3 hx.2
    simpa [hf3] using h
  have hg_ge_one : ∀ x ∈ Set.Icc (1 : ℝ) 3, 1 ≤ g x :=
    fun x hx => (hgmaps hx).1
  have hg_le_three : ∀ x ∈ Set.Icc (1 : ℝ) 3, g x ≤ 3 :=
    fun x hx => (hgmaps hx).2
  let μ : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 3)
  have hμfin : MeasureTheory.IsFiniteMeasure μ := by
    change MeasureTheory.IsFiniteMeasure
      (volume.restrict (Set.Icc (1 : ℝ) 3))
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  have hfsub_int : Integrable (fun x : ℝ => f x - 1) μ := by
    have h1 : Integrable f μ := by
      simpa only [MeasureTheory.IntegrableOn, μ] using hfIcc
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
    have hsub := h1.sub hconst
    have hfun : (f - fun _ : ℝ => (1 : ℝ)) = fun x : ℝ => f x - 1 := by
      ext x
      simp only [Pi.sub_apply]
    rw [hfun] at hsub
    exact hsub
  have hfsub_nonneg : 0 ≤ᵐ[μ] (fun x : ℝ => f x - 1) := by
    refine ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro x hx
    change 0 ≤ f x - 1
    linarith [hf_ge_one x hx]
  have hlayer :
      (∫ ω : ℝ, (f ω - 1) ∂μ) =
        ∫ t in Set.Ioi (0 : ℝ), μ.real {a : ℝ | t < f a - 1} := by
    simpa only using hfsub_int.integral_eq_integral_meas_lt hfsub_nonneg
  -- 计算层饼右端的被积测度函数
  let H : ℝ → ℝ := fun t => if 0 < t then (if t < 2 then 3 - g (t + 1) else 0) else 0
  have hH : ∀ t ∈ Set.Ioi (0 : ℝ), μ.real {a : ℝ | t < f a - 1} = H t := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases ht2 : t < 2
    · have huIcc : t + 1 ∈ Set.Icc (1 : ℝ) 3 := by constructor <;> linarith
      have hgu_mem : g (t + 1) ∈ Set.Icc (1 : ℝ) 3 := hgmaps huIcc
      have hgu_inv : f (g (t + 1)) = t + 1 := hfg (t + 1) huIcc
      have hset : {a : ℝ | t < f a - 1} ∩ Set.Icc (1 : ℝ) 3 =
          Set.Ioc (g (t + 1)) 3 := by
        ext a
        constructor
        · rintro ⟨haS, haIcc⟩
          have haS' : t < f a - 1 := haS
          have hfa : t + 1 < f a := by linarith
          have hga : g (t + 1) < a := by
            have hiff := hfmono.lt_iff_lt hgu_mem haIcc
            have hlt : f (g (t + 1)) < f a := by
              rw [hgu_inv]
              exact hfa
            exact hiff.mp hlt
          exact ⟨hga, haIcc.2⟩
        · rintro ⟨hga, ha3⟩
          have ha1 : 1 ≤ a := by linarith [hgu_mem.1]
          have haIcc : a ∈ Set.Icc (1 : ℝ) 3 := ⟨ha1, ha3⟩
          have hlt : f (g (t + 1)) < f a :=
            (hfmono.lt_iff_lt hgu_mem haIcc).mpr hga
          rw [hgu_inv] at hlt
          refine ⟨?_, haIcc⟩
          change t < f a - 1
          linarith
      have hreal : μ.real {a : ℝ | t < f a - 1} =
          volume.real (Set.Ioc (g (t + 1)) 3) := by
        dsimp only [μ]
        rw [Measure.real_def, Measure.real_def, Measure.restrict_apply' measurableSet_Icc, hset]
      have hvol : volume.real (Set.Ioc (g (t + 1)) 3) = 3 - g (t + 1) := by
        rw [Real.volume_real_Ioc, max_eq_left]
        exact sub_nonneg.mpr hgu_mem.2
      rw [hreal, hvol]
      simp [H, ht0, ht2]
    · have htge : 2 ≤ t := le_of_not_gt ht2
      have hset_empty : {a : ℝ | t < f a - 1} ∩ Set.Icc (1 : ℝ) 3 = ∅ := by
        ext a
        constructor
        · rintro ⟨haS, haIcc⟩
          have haS' : t < f a - 1 := haS
          have hfa := hf_le_three a haIcc
          linarith
        · simp
      have hreal0 : μ.real {a : ℝ | t < f a - 1} = 0 := by
        dsimp only [μ]
        rw [Measure.real_def, Measure.restrict_apply' measurableSet_Icc,
          hset_empty, measure_empty]
        simp
      rw [hreal0]
      simp [H, ht0, ht2]
  have hsupp : Function.support H ⊆ Set.Ioc (0 : ℝ) 2 := by
    intro t ht
    have hnz : H t ≠ 0 := by simpa [Function.mem_support] using ht
    have htpos : 0 < t := by
      by_contra h
      have h' : ¬ 0 < t := h
      simp [H, h'] at hnz
    refine ⟨htpos, ?_⟩
    by_contra hle
    have hlt2 : ¬ t < 2 := by linarith
    simp [H, htpos, hlt2] at hnz
  have hright_calc : (∫ u in (1 : ℝ)..3, (3 - g u)) =
      6 - ∫ u in (1 : ℝ)..3, g u := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hgint,
      intervalIntegral.integral_const]
    norm_num [smul_eq_mul]
  have hlayer_eq : (∫ ω : ℝ, (f ω - 1) ∂μ) =
      6 - ∫ x in (1 : ℝ)..3, g x := by
    calc
      ∫ ω : ℝ, (f ω - 1) ∂μ
          = ∫ t in Set.Ioi (0 : ℝ), μ.real {a : ℝ | t < f a - 1} := hlayer
      _ = ∫ t in Set.Ioi (0 : ℝ), H t := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro t ht
            exact hH t ht
      _ = ∫ t : ℝ, H t := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
            intro t ht
            have hnot : ¬ 0 < t := by simpa using ht
            simp [H, hnot]
      _ = ∫ t in (0 : ℝ)..2, H t := by
            rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
      _ = ∫ t in (0 : ℝ)..2, (3 - g (t + 1)) := by
            apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
            intro t ht
            have ht0 : 0 < t := ht.1
            have ht2 : t < 2 := ht.2
            simp [H, ht0, ht2]
      _ = ∫ u in (1 : ℝ)..3, (3 - g u) := by
            rw [intervalIntegral.integral_comp_add_right (fun u : ℝ => 3 - g u) 1]
            norm_num
      _ = 6 - ∫ x in (1 : ℝ)..3, g x := hright_calc
  have hleft_calc : (∫ ω : ℝ, (f ω - 1) ∂μ) =
      (∫ x in (1 : ℝ)..3, f x) - 2 := by
    have h1 : (∫ ω : ℝ, (f ω - 1) ∂μ) =
        ∫ x in Set.Icc (1 : ℝ) 3, (f x - 1) := by
      dsimp only [μ]
    have h2 : (∫ x in Set.Icc (1 : ℝ) 3, (f x - 1)) =
        ∫ x in Set.Ioc (1 : ℝ) 3, (f x - 1) :=
      integral_Icc_eq_integral_Ioc
    have h3 : (∫ x in Set.Ioc (1 : ℝ) 3, (f x - 1)) =
        ∫ x in (1 : ℝ)..3, (f x - 1) :=
      (intervalIntegral.integral_of_le hle13).symm
    have h4 : (∫ x in (1 : ℝ)..3, (f x - 1)) =
        (∫ x in (1 : ℝ)..3, f x) - 2 := by
      rw [intervalIntegral.integral_sub hfint intervalIntegrable_const,
        intervalIntegral.integral_const]
      norm_num [smul_eq_mul]
    rw [h1, h2, h3, h4]
  have : (∫ x in (1 : ℝ)..3, f x) - 2 =
      6 - ∫ x in (1 : ℝ)..3, g x := by
    rw [← hleft_calc, hlayer_eq]
  linarith

/-- 第 6(3) 题：由 (1) 得 $fg/x\le f+g-x$，再由 (2) 与 $\int_1^3 x=4$ 得不等式。 -/
theorem p6_3 : p6_3_stmt := by
  intro f g hfmono hf1 hf3 hinv hfint hgint
  have hp1 := p6_1 f g hfmono hf1 hf3 hinv hfint hgint
  have hp2 := p6_2 f g hfmono hf1 hf3 hinv hfint hgint
  rcases hinv with ⟨hfmaps, hgmaps, hgf, hfg⟩
  have hgmono : StrictMonoOn g (Set.Icc (1 : ℝ) 3) :=
    inverse_strictMonoOn hfmono ⟨hfmaps, hgmaps, hgf, hfg⟩
  have hf_mono : MonotoneOn f (Set.Icc (1 : ℝ) 3) := hfmono.monotoneOn
  have hg_mono : MonotoneOn g (Set.Icc (1 : ℝ) 3) := hgmono.monotoneOn
  have hle13 : (1 : ℝ) ≤ 3 := by norm_num
  have hf_ge_one : ∀ x ∈ Set.Icc (1 : ℝ) 3, 1 ≤ f x := by
    intro x hx
    have hx1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 3 := by constructor <;> norm_num
    have h := hf_mono hx1 hx hx.1
    simpa [hf1] using h
  have hf_le_three : ∀ x ∈ Set.Icc (1 : ℝ) 3, f x ≤ 3 := by
    intro x hx
    have hx3 : (3 : ℝ) ∈ Set.Icc (1 : ℝ) 3 := by constructor <;> norm_num
    have h := hf_mono hx hx3 hx.2
    simpa [hf3] using h
  have hg_ge_one : ∀ x ∈ Set.Icc (1 : ℝ) 3, 1 ≤ g x :=
    fun x hx => (hgmaps hx).1
  have hg_le_three : ∀ x ∈ Set.Icc (1 : ℝ) 3, g x ≤ 3 :=
    fun x hx => (hgmaps hx).2
  -- 左端函数的可积性：有界且几乎处处强可测
  have hf_ae : AEStronglyMeasurable f (volume.restrict (Set.Icc (1 : ℝ) 3)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hf_mono).aestronglyMeasurable
  have hg_ae : AEStronglyMeasurable g (volume.restrict (Set.Icc (1 : ℝ) 3)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hg_mono).aestronglyMeasurable
  have hinv_cont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (1 : ℝ) 3) := by
    refine continuousOn_inv₀.mono ?_
    intro x hx
    change x ≠ 0
    linarith [hx.1]
  have hinv_ae : AEStronglyMeasurable (fun x : ℝ => x⁻¹)
      (volume.restrict (Set.Icc (1 : ℝ) 3)) :=
    hinv_cont.aestronglyMeasurable measurableSet_Icc
  have hfg_ae : AEStronglyMeasurable (fun x : ℝ => f x * g x / x)
      (volume.restrict (Set.Icc (1 : ℝ) 3)) := by
    have hmul := (hf_ae.mul hg_ae).mul hinv_ae
    have hfun : (fun x : ℝ => f x * g x / x) =
        (f * g) * (fun x : ℝ => x⁻¹) := by
      ext x
      simp only [Pi.mul_apply, div_eq_mul_inv]
    rw [hfun]
    exact hmul
  have hfg_bound : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (1 : ℝ) 3)),
      ‖f x * g x / x‖ ≤ 9 := by
    refine ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    have hxpos : 0 < x := by linarith
    have hfabs : |f x| ≤ 3 := by
      exact abs_le.mpr ⟨by linarith [hf_ge_one x hx], hf_le_three x hx⟩
    have hgabs : |g x| ≤ 3 := by
      exact abs_le.mpr ⟨by linarith [hg_ge_one x hx], hg_le_three x hx⟩
    have hnum : |f x| * |g x| ≤ 9 := by
      have h := mul_le_mul hfabs hgabs (abs_nonneg _) (by norm_num)
      norm_num at h
      exact h
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hxpos]
    calc
      |f x| * |g x| / x ≤ 9 / x :=
        div_le_div_of_nonneg_right hnum hxpos.le
      _ ≤ 9 := by
        rw [div_le_iff₀ hxpos]
        nlinarith
  have hfinite_Icc : volume (Set.Icc (1 : ℝ) 3) < ⊤ := by
    rw [Real.volume_Icc]
    simp
  have hint_mul_Icc : IntegrableOn (fun x : ℝ => f x * g x / x)
      (Set.Icc (1 : ℝ) 3) volume :=
    MeasureTheory.IntegrableOn.of_bound hfinite_Icc hfg_ae 9 hfg_bound
  have hint_mul : IntervalIntegrable (fun x : ℝ => f x * g x / x) volume 1 3 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle13).mpr hint_mul_Icc
  have hid_int : IntervalIntegrable (fun x : ℝ => x) volume 1 3 :=
    continuous_id.intervalIntegrable 1 3
  have hint_rhs : IntervalIntegrable (fun x : ℝ => f x + g x - x) volume 1 3 :=
    (hfint.add hgint).sub hid_int
  have hpoint : ∀ x ∈ Set.Icc (1 : ℝ) 3, f x * g x / x ≤ f x + g x - x := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hp := hp1 x hx
    rw [div_le_iff₀ hxpos]
    nlinarith [hp]
  have hmono_int := intervalIntegral.integral_mono_on hle13 hint_mul hint_rhs hpoint
  have hrhs_calc : (∫ x in (1 : ℝ)..3, f x + g x - x) = 4 := by
    have hfg_int : IntervalIntegrable (fun x : ℝ => f x + g x) volume 1 3 :=
      hfint.add hgint
    rw [intervalIntegral.integral_sub hfg_int hid_int,
      intervalIntegral.integral_add hfint hgint, integral_id]
    norm_num
    linarith
  rw [hrhs_calc] at hmono_int
  exact hmono_int

/-- 第 6 题：三个小问同时成立。 -/
theorem p6 : p6_stmt := ⟨p6_1, p6_2, p6_3⟩

end

end awesome_exams.ma101a.final.y2025_fall.p6

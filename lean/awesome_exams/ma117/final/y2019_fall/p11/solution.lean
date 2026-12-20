module

public import awesome_exams.ma117.final.y2019_fall.p11.statement
import Mathlib.Tactic.Lemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p11

open MeasureTheory Filter
open scoped Topology Interval

public section

private noncomputable abbrev I11 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in ((1 : ℝ) / x)..(1 : ℝ), f u

private noncomputable abbrev J11 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (1 : ℝ)..((1 : ℝ) / x), f u / u ^ 2

private lemma hasDerivAt_I11 {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ∫ u in ((1 : ℝ) / y)..(1 : ℝ), f u)
      (f (1 / x) / x ^ 2) x := by
  have hxinv : 0 < (1 : ℝ) / x := by positivity
  have hcontAt : ContinuousAt f (1 / x) :=
    hf_cont.continuousAt (isOpen_Ioi.mem_nhds hxinv)
  have hsub : Set.uIcc ((1 : ℝ) / x) 1 ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lt_of_lt_of_le hxinv h1
    · exact lt_of_lt_of_le one_pos h1
  have hint : IntervalIntegrable f volume ((1 : ℝ) / x) 1 :=
    (hf_cont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (𝓝 (1 / x)) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hf_cont (1 / x) hxinv
  have hinner : HasDerivAt (fun v : ℝ => ∫ u in v..(1 : ℝ), f u) (-(f (1 / x))) (1 / x) :=
    intervalIntegral.integral_hasDerivAt_left hint hmeas hcontAt
  have hinv : HasDerivAt (fun y : ℝ => (1 : ℝ) / y) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx.ne'
  have hcomp := hinner.comp x hinv
  convert hcomp using 1
  · funext y
    rfl
  · field_simp [hx.ne']

private lemma hasDerivAt_J11 {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ∫ u in (1 : ℝ)..((1 : ℝ) / y), f u / u ^ 2)
      (-(f (1 / x))) x := by
  have hxinv : 0 < (1 : ℝ) / x := by positivity
  have hg_cont : ContinuousOn (fun u : ℝ => f u / u ^ 2) (Set.Ioi (0 : ℝ)) := by
    refine hf_cont.div ((continuous_id.pow 2).continuousOn) ?_
    intro u hu
    exact pow_ne_zero 2 (ne_of_gt hu)
  have hcontAt : ContinuousAt (fun u : ℝ => f u / u ^ 2) (1 / x) :=
    hg_cont.continuousAt (isOpen_Ioi.mem_nhds hxinv)
  have hsub : Set.uIcc (1 : ℝ) ((1 : ℝ) / x) ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lt_of_lt_of_le one_pos h1
    · exact lt_of_lt_of_le hxinv h1
  have hint : IntervalIntegrable (fun u : ℝ => f u / u ^ 2) volume (1 : ℝ) ((1 : ℝ) / x) :=
    (hg_cont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ => f u / u ^ 2) (𝓝 (1 / x)) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hg_cont (1 / x) hxinv
  have hinner : HasDerivAt (fun v : ℝ => ∫ u in (1 : ℝ)..v, f u / u ^ 2)
      (f (1 / x) / (1 / x) ^ 2) (1 / x) :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hinv : HasDerivAt (fun y : ℝ => (1 : ℝ) / y) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx.ne'
  have hcomp := hinner.comp x hinv
  convert hcomp using 1
  · funext y
    rfl
  · field_simp [hx.ne']

private lemma hasDerivAt_F {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (F f) (I11 f x + f (1 / x) * (1 / x - 1)) x := by
  have hI := hasDerivAt_I11 hf_cont hx
  have hJ := hasDerivAt_J11 hf_cont hx
  have hxid := hasDerivAt_id x
  have hprod := hxid.mul hI
  have hsum := hprod.add hJ
  have hFeq : F f = fun y : ℝ => y * I11 f y + J11 f y := by
    funext y
    simp only [F, I11, J11, intervalIntegral.integral_const_mul]
  rw [hFeq]
  convert hsum using 1
  · funext y
    rfl
  · simp only [one_mul, id_eq]
    field_simp [hx.ne']
    ring


private noncomputable abbrev E11 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  I11 f x + f (1 / x) * (1 / x - 1)

private noncomputable abbrev D11 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f (1 / x) * (1 - 1 / x) / x ^ 2

private lemma hasDerivAt_E11 {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (E11 f) (D11 f x) x := by
  have hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)) := hf_diff.continuousOn
  have hI := hasDerivAt_I11 hf_cont hx
  have hxinv : 0 < (1 : ℝ) / x := by positivity
  have hinv : HasDerivAt (fun y : ℝ => (1 : ℝ) / y) (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx.ne'
  have hf_at : HasDerivAt f (deriv f (1 / x)) (1 / x) :=
    (hf_diff.differentiableAt (isOpen_Ioi.mem_nhds hxinv)).hasDerivAt
  have hcomp := hf_at.comp x hinv
  have hfcomp : HasDerivAt (fun y : ℝ => f (1 / y))
      (deriv f (1 / x) * (-(x ^ 2)⁻¹)) x := by
    convert hcomp using 1
    funext y
    rfl
  have hfactor : HasDerivAt (fun y : ℝ => (1 : ℝ) / y - 1) (-(x ^ 2)⁻¹) x :=
    hinv.sub_const 1
  have hprod := hfcomp.mul hfactor
  have hprod' : HasDerivAt (fun y : ℝ => f (1 / y) * (1 / y - 1))
      (deriv f (1 / x) * (-(x ^ 2)⁻¹) * (1 / x - 1) +
        f (1 / x) * (-(x ^ 2)⁻¹)) x := by
    convert hprod using 1
  have hsum := hI.add hprod'
  convert hsum using 1
  dsimp [D11]
  field_simp [hx.ne']
  ring

private lemma deriv_deriv_F {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    deriv (deriv (F f)) x = D11 f x := by
  have heq : deriv (F f) =ᶠ[𝓝 x] E11 f := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_F hf_diff.continuousOn hy).deriv
  have h1 : deriv (deriv (F f)) x = deriv (E11 f) x := heq.deriv_eq
  rw [h1, (hasDerivAt_E11 hf_diff hx).deriv]

private lemma hf_strictMonoOn {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) :
    StrictMonoOn f (Set.Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hf_diff.continuousOn ?_
  intro x hx
  rw [interior_Ioi] at hx
  exact hf_pos x hx

private lemma E11_eq_integral_of_one_lt {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ))) {x : ℝ} (hx : 1 < x) :
    E11 f x = ∫ u in ((1 : ℝ) / x)..(1 : ℝ), (f u - f (1 / x)) := by
  have hx0 : 0 < x := by linarith
  have hxinv : 0 < (1 : ℝ) / x := by positivity
  have hsub : Set.uIcc ((1 : ℝ) / x) 1 ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lt_of_lt_of_le hxinv h1
    · exact lt_of_lt_of_le one_pos h1
  have hint_f : IntervalIntegrable f volume ((1 : ℝ) / x) 1 :=
    (hf_cont.mono hsub).intervalIntegrable
  have hint_c : IntervalIntegrable (fun _ : ℝ => f (1 / x)) volume ((1 : ℝ) / x) 1 :=
    continuous_const.intervalIntegrable _ _
  have hsubint : (∫ u in ((1 : ℝ) / x)..(1 : ℝ), (f u - f (1 / x))) =
      (∫ u in ((1 : ℝ) / x)..(1 : ℝ), f u) - ∫ u in ((1 : ℝ) / x)..(1 : ℝ), f (1 / x) :=
    intervalIntegral.integral_sub hint_f hint_c
  have hcint : (∫ u in ((1 : ℝ) / x)..(1 : ℝ), f (1 / x)) =
      f (1 / x) * (1 - 1 / x) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  simp only [E11, I11]
  rw [hsubint, hcint]
  ring

private lemma E11_eq_integral_of_lt_one {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ))) {x : ℝ} (hx0 : 0 < x) (_hx1 : x < 1) :
    E11 f x = ∫ u in (1 : ℝ)..((1 : ℝ) / x), (f (1 / x) - f u) := by
  have hxinv : 0 < (1 : ℝ) / x := by positivity
  have hsub : Set.uIcc (1 : ℝ) ((1 : ℝ) / x) ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact lt_of_lt_of_le one_pos h1
    · exact lt_of_lt_of_le hxinv h1
  have hint_f : IntervalIntegrable f volume (1 : ℝ) ((1 : ℝ) / x) :=
    (hf_cont.mono hsub).intervalIntegrable
  have hint_c : IntervalIntegrable (fun _ : ℝ => f (1 / x)) volume (1 : ℝ) ((1 : ℝ) / x) :=
    continuous_const.intervalIntegrable _ _
  have hsubint : (∫ u in (1 : ℝ)..((1 : ℝ) / x), (f (1 / x) - f u)) =
      (∫ u in (1 : ℝ)..((1 : ℝ) / x), f (1 / x)) - ∫ u in (1 : ℝ)..((1 : ℝ) / x), f u :=
    intervalIntegral.integral_sub hint_c hint_f
  have hcint : (∫ u in (1 : ℝ)..((1 : ℝ) / x), f (1 / x)) =
      f (1 / x) * (1 / x - 1) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hsymm : (∫ u in (1 : ℝ)..((1 : ℝ) / x), f u) =
      -(∫ u in ((1 : ℝ) / x)..(1 : ℝ), f u) := by
    rw [intervalIntegral.integral_symm]
  simp only [E11, I11]
  rw [hsubint, hcint, hsymm]
  ring

private lemma E11_pos_of_one_lt {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) {x : ℝ} (hx : 1 < x) :
    0 < E11 f x := by
  have hx0 : 0 < x := by linarith
  have hxinv : 0 < (1 : ℝ) / x := by positivity
  have hlt : (1 : ℝ) / x < 1 := by
    rw [div_lt_iff₀ hx0]
    linarith
  have hcont_int : ContinuousOn (fun u : ℝ => f u - f (1 / x)) (Set.Icc ((1 : ℝ) / x) 1) := by
    have hf_on : ContinuousOn f (Set.Icc ((1 : ℝ) / x) 1) :=
      hf_diff.continuousOn.mono (by
        intro t ht
        exact lt_of_lt_of_le hxinv ht.1)
    exact hf_on.sub continuousOn_const
  have hle : ∀ u ∈ Set.Ioc ((1 : ℝ) / x) 1, 0 ≤ f u - f (1 / x) := by
    intro u hu
    have hu_gt : (1 : ℝ) / x < u := hu.1
    have humem : u ∈ Set.Ioi (0 : ℝ) := by
      exact lt_trans hxinv hu_gt
    have ha_mem : (1 : ℝ) / x ∈ Set.Ioi (0 : ℝ) := hxinv
    have hmono := hf_strictMonoOn hf_diff hf_pos
    have : f ((1 : ℝ) / x) < f u := hmono ha_mem humem hu_gt
    linarith
  have hex : ∃ c ∈ Set.Icc ((1 : ℝ) / x) 1, 0 < f c - f (1 / x) := by
    refine ⟨1, ⟨hlt.le, le_rfl⟩, ?_⟩
    have hmono := hf_strictMonoOn hf_diff hf_pos
    have h1mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr one_pos
    have : f ((1 : ℝ) / x) < f 1 := hmono hxinv h1mem hlt
    linarith
  have hposint : 0 < ∫ u in ((1 : ℝ) / x)..(1 : ℝ), (f u - f (1 / x)) :=
    intervalIntegral.integral_pos hlt hcont_int hle hex
  rw [E11_eq_integral_of_one_lt hf_diff.continuousOn hx]
  exact hposint

private lemma E11_pos_of_lt_one {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    0 < E11 f x := by
  have hxinv : 0 < (1 : ℝ) / x := by positivity
  have hlt : 1 < (1 : ℝ) / x := by
    rw [one_lt_div hx0]
    linarith
  have hcont_int : ContinuousOn (fun u : ℝ => f (1 / x) - f u) (Set.Icc (1 : ℝ) ((1 : ℝ) / x)) := by
    have hf_on : ContinuousOn f (Set.Icc (1 : ℝ) ((1 : ℝ) / x)) :=
      hf_diff.continuousOn.mono (by
        intro t ht
        exact lt_of_lt_of_le one_pos ht.1)
    exact continuousOn_const.sub hf_on
  have hle : ∀ u ∈ Set.Ioc (1 : ℝ) ((1 : ℝ) / x), 0 ≤ f (1 / x) - f u := by
    intro u hu
    have hu_gt : (1 : ℝ) < u := hu.1
    have hu_mem : u ∈ Set.Ioi (0 : ℝ) := lt_trans one_pos hu_gt
    have hmono := hf_strictMonoOn hf_diff hf_pos
    rcases lt_or_eq_of_le hu.2 with hult | hueq
    · have : f u < f (1 / x) := hmono hu_mem hxinv hult
      linarith
    · rw [hueq]
      linarith
  have hex : ∃ c ∈ Set.Icc (1 : ℝ) ((1 : ℝ) / x), 0 < f (1 / x) - f c := by
    refine ⟨1, ⟨le_rfl, hlt.le⟩, ?_⟩
    have hmono := hf_strictMonoOn hf_diff hf_pos
    have h1mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr one_pos
    have : f 1 < f (1 / x) := hmono h1mem hxinv hlt
    linarith
  have hposint : 0 < ∫ u in (1 : ℝ)..((1 : ℝ) / x), (f (1 / x) - f u) :=
    intervalIntegral.integral_pos hlt hcont_int hle hex
  rw [E11_eq_integral_of_lt_one hf_diff.continuousOn hx0 hx1]
  exact hposint

private lemma E11_eq_zero_one {f : ℝ → ℝ} : E11 f 1 = 0 := by
  simp [E11, I11]

private lemma hasDerivAt_deriv_F {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ))) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (F f)) (D11 f x) x := by
  have heq : deriv (F f) =ᶠ[𝓝 x] E11 f := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_F hf_diff.continuousOn hy).deriv
  exact (hasDerivAt_E11 hf_diff hx).congr_of_eventuallyEq heq

private lemma D11_pos_of_one_lt {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) {x : ℝ} (hx : 1 < x) :
    0 < D11 f x := by
  have hx0 : 0 < x := by linarith
  have hxinv : 0 < (1 : ℝ) / x := by positivity
  have hd : 0 < deriv f (1 / x) := hf_pos (1 / x) hxinv
  have hsmall : (1 : ℝ) / x < 1 := by
    rw [div_lt_iff₀ hx0]
    linarith
  have hfac : 0 < 1 - 1 / x := by linarith
  have hx2 : 0 < x ^ 2 := pow_pos hx0 2
  simp only [D11]
  exact div_pos (mul_pos hd hfac) hx2

private lemma D11_neg_of_lt_one {f : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    D11 f x < 0 := by
  have hxinv : 0 < (1 : ℝ) / x := by positivity
  have hd : 0 < deriv f (1 / x) := hf_pos (1 / x) hxinv
  have hbig : 1 < (1 : ℝ) / x := by
    rw [one_lt_div hx0]
    linarith
  have hfac : 1 - 1 / x < 0 := by linarith
  have hx2 : 0 < x ^ 2 := pow_pos hx0 2
  simp only [D11]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd hfac) hx2

private lemma D11_eq_zero_one {f : ℝ → ℝ} : D11 f 1 = 0 := by
  simp [D11]

private lemma deriv_F_pos_left {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    0 < deriv (F f) x := by
  rw [(hasDerivAt_F hf_diff.continuousOn hx0).deriv]
  exact E11_pos_of_lt_one hf_diff hf_pos hx0 hx1

private lemma deriv_F_pos_right {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) {x : ℝ} (hx : 1 < x) :
    0 < deriv (F f) x := by
  rw [(hasDerivAt_F hf_diff.continuousOn (by linarith : 0 < x)).deriv]
  exact E11_pos_of_one_lt hf_diff hf_pos hx

private lemma deriv_F_one {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ))) :
    deriv (F f) 1 = 0 := by
  have hx : (0 : ℝ) < 1 := one_pos
  rw [(hasDerivAt_F hf_diff.continuousOn hx).deriv]
  exact E11_eq_zero_one

private lemma F_strictMonoOn {f : ℝ → ℝ} (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) :
    StrictMonoOn (F f) (Set.Ioi (0 : ℝ)) := by
  have hF_diffOn : DifferentiableOn ℝ (F f) (Set.Ioi (0 : ℝ)) := fun x hx =>
    (hasDerivAt_F hf_diff.continuousOn hx).differentiableAt.differentiableWithinAt
  have hF_contOn : ContinuousOn (F f) (Set.Ioi (0 : ℝ)) := hF_diffOn.continuousOn
  have hmono_left : StrictMonoOn (F f) (Set.Ioo (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) 1)
      (hF_contOn.mono (fun x hx => hx.1)) ?_
    intro x hx
    rw [interior_Ioo] at hx
    exact deriv_F_pos_left hf_diff hf_pos hx.1 hx.2
  have hmono_right : StrictMonoOn (F f) (Set.Ioi (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (1 : ℝ))
      (hF_contOn.mono (fun x hx => Set.mem_Ioi.mpr (lt_trans one_pos (Set.mem_Ioi.mp hx)))) ?_
    intro x hx
    rw [interior_Ioi] at hx
    exact deriv_F_pos_right hf_diff hf_pos hx
  have hlt_one : ∀ x : ℝ, 0 < x → x < 1 → F f x < F f 1 := by
    intro x hx0 hx1
    have hcont : ContinuousOn (F f) (Set.Icc x 1) :=
      hF_contOn.mono (by intro t ht; exact lt_of_lt_of_le hx0 ht.1)
    have hdiff : DifferentiableOn ℝ (F f) (Set.Ioo x 1) :=
      hF_diffOn.mono (by intro t ht; exact lt_trans hx0 ht.1)
    rcases exists_deriv_eq_slope (F f) hx1 hcont hdiff with ⟨c, hc, hcderiv⟩
    have hc0 : 0 < c := lt_trans hx0 hc.1
    have hc1 : c < 1 := hc.2
    have hderivc : 0 < deriv (F f) c := deriv_F_pos_left hf_diff hf_pos hc0 hc1
    have hposratio : 0 < (F f 1 - F f x) / (1 - x) := by
      rw [← hcderiv]
      exact hderivc
    have hden : 0 < 1 - x := by linarith
    have hmul := mul_pos hposratio hden
    rw [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  have hgt_one : ∀ y : ℝ, 1 < y → F f 1 < F f y := by
    intro y hy
    have hcont : ContinuousOn (F f) (Set.Icc 1 y) :=
      hF_contOn.mono (by intro t ht; exact lt_of_lt_of_le one_pos ht.1)
    have hdiff : DifferentiableOn ℝ (F f) (Set.Ioo 1 y) :=
      hF_diffOn.mono (by intro t ht; exact lt_trans one_pos ht.1)
    rcases exists_deriv_eq_slope (F f) hy hcont hdiff with ⟨c, hc, hcderiv⟩
    have hc1 : 1 < c := hc.1
    have hderivc : 0 < deriv (F f) c := deriv_F_pos_right hf_diff hf_pos hc1
    have hposratio : 0 < (F f y - F f 1) / (y - 1) := by
      rw [← hcderiv]
      exact hderivc
    have hden : 0 < y - 1 := by linarith
    have hmul := mul_pos hposratio hden
    rw [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  intro x hx y hy hxy
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  rcases lt_trichotomy y 1 with hy1 | rfl | hy1
  · exact hmono_left (Set.mem_Ioo.mpr ⟨hxpos, hxy.trans hy1⟩) (Set.mem_Ioo.mpr ⟨hypos, hy1⟩) hxy
  · exact hlt_one x hxpos hxy
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · exact (hlt_one x hxpos hx1).trans (hgt_one y hy1)
    · exact hgt_one y hy1
    · exact hmono_right (Set.mem_Ioi.mpr hx1) (Set.mem_Ioi.mpr hy1) hxy


private lemma deriv_deriv_pos_right {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) {x : ℝ} (hx : 1 < x) :
    0 < deriv (deriv (F f)) x := by
  rw [(hasDerivAt_deriv_F hf_diff (by linarith : 0 < x)).deriv]
  exact D11_pos_of_one_lt hf_pos hx

private lemma deriv_deriv_neg_left {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    deriv (deriv (F f)) x < 0 := by
  rw [(hasDerivAt_deriv_F hf_diff hx0).deriv]
  exact D11_neg_of_lt_one hf_pos hx0 hx1

private lemma deriv_deriv_one {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ))) :
    deriv (deriv (F f)) 1 = 0 := by
  rw [deriv_deriv_F hf_diff one_pos]
  exact D11_eq_zero_one

private lemma F_strictConvexOn_right {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) :
    StrictConvexOn ℝ (Set.Ioi (1 : ℝ)) (F f) := by
  have hF_diffOn : DifferentiableOn ℝ (F f) (Set.Ioi (0 : ℝ)) := fun x hx =>
    (hasDerivAt_F hf_diff.continuousOn hx).differentiableAt.differentiableWithinAt
  have hF_contOn : ContinuousOn (F f) (Set.Ioi (0 : ℝ)) := hF_diffOn.continuousOn
  have hderiv_diffOn : DifferentiableOn ℝ (deriv (F f)) (Set.Ioi (0 : ℝ)) := fun x hx =>
    (hasDerivAt_deriv_F hf_diff hx).differentiableAt.differentiableWithinAt
  have hderiv_contOn : ContinuousOn (deriv (F f)) (Set.Ioi (1 : ℝ)) :=
    hderiv_diffOn.continuousOn.mono
      (fun x hx => Set.mem_Ioi.mpr (lt_trans one_pos (Set.mem_Ioi.mp hx)))
  have hderiv_mono : StrictMonoOn (deriv (F f)) (Set.Ioi (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (1 : ℝ)) hderiv_contOn ?_
    intro x hx
    rw [interior_Ioi] at hx
    exact deriv_deriv_pos_right hf_diff hf_pos (Set.mem_Ioi.mp hx)
  have hderiv_mono' : StrictMonoOn (deriv (F f)) (interior (Set.Ioi (1 : ℝ))) := by
    simpa [interior_Ioi] using hderiv_mono
  exact hderiv_mono'.strictConvexOn_of_deriv (convex_Ioi (1 : ℝ))
    (hF_contOn.mono (fun x hx => Set.mem_Ioi.mpr (lt_trans one_pos (Set.mem_Ioi.mp hx))))

private lemma F_strictConcaveOn_left {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)))
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) :
    StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (F f) := by
  have hF_diffOn : DifferentiableOn ℝ (F f) (Set.Ioi (0 : ℝ)) := fun x hx =>
    (hasDerivAt_F hf_diff.continuousOn hx).differentiableAt.differentiableWithinAt
  have hF_contOn : ContinuousOn (F f) (Set.Ioi (0 : ℝ)) := hF_diffOn.continuousOn
  have hderiv_diffOn : DifferentiableOn ℝ (deriv (F f)) (Set.Ioi (0 : ℝ)) := fun x hx =>
    (hasDerivAt_deriv_F hf_diff hx).differentiableAt.differentiableWithinAt
  have hderiv_contOn : ContinuousOn (deriv (F f)) (Set.Ioo (0 : ℝ) 1) :=
    hderiv_diffOn.continuousOn.mono (fun x hx => hx.1)
  have hderiv_anti : StrictAntiOn (deriv (F f)) (Set.Ioo (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) 1) hderiv_contOn ?_
    intro x hx
    rw [interior_Ioo] at hx
    exact deriv_deriv_neg_left hf_diff hf_pos hx.1 hx.2
  have hderiv_anti' : StrictAntiOn (deriv (F f)) (interior (Set.Ioo (0 : ℝ) 1)) := by
    simpa [interior_Ioo] using hderiv_anti
  exact hderiv_anti'.strictConcaveOn_of_deriv (convex_Ioo (0 : ℝ) 1)
    (hF_contOn.mono (fun x hx => hx.1))

theorem p11_1 : p11_1_stmt := by
  intro f hf_diff hf_pos
  refine ⟨F_strictMonoOn hf_diff hf_pos, ?_, ?_, ?_⟩
  · intro x hx
    exact deriv_F_pos_left hf_diff hf_pos (Set.mem_Ioo.mp hx).1 (Set.mem_Ioo.mp hx).2
  · intro x hx
    exact deriv_F_pos_right hf_diff hf_pos (Set.mem_Ioi.mp hx)
  · exact deriv_F_one hf_diff

theorem p11_2 : p11_2_stmt := by
  intro f hf_diff hf_pos
  refine ⟨F_strictConvexOn_right hf_diff hf_pos, F_strictConcaveOn_left hf_diff hf_pos, ?_, ?_, ?_⟩
  · intro x hx
    exact deriv_deriv_pos_right hf_diff hf_pos (Set.mem_Ioi.mp hx)
  · intro x hx
    exact deriv_deriv_neg_left hf_diff hf_pos (Set.mem_Ioo.mp hx).1 (Set.mem_Ioo.mp hx).2
  · exact deriv_deriv_one hf_diff

theorem p11 : p11_stmt := ⟨p11_1, p11_2⟩

end

end awesome_exams.ma117.final.y2019_fall.p11

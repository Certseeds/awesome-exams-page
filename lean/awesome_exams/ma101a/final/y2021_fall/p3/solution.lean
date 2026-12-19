module

public import awesome_exams.ma101a.final.y2021_fall.p3.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Lemma


set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2021_fall.p3

open Filter
open scoped Topology

public section

private noncomputable def Fa0 (x : ℝ) : ℝ :=
  2 * Real.log (1 + x) - 2 * Real.sin x + x ^ 2

private noncomputable def Fa1 (x : ℝ) : ℝ :=
  2 / (1 + x) - 2 * Real.cos x + 2 * x

private noncomputable def Fa2 (x : ℝ) : ℝ :=
  -2 / (1 + x) ^ 2 + 2 * Real.sin x + 2

private noncomputable def Ga0 (x : ℝ) : ℝ :=
  Real.sin x ^ 3

private noncomputable def Ga1 (x : ℝ) : ℝ :=
  3 * Real.sin x ^ 2 * Real.cos x

private noncomputable def Ga2 (x : ℝ) : ℝ :=
  6 * Real.sin x * Real.cos x ^ 2 - 3 * Real.sin x ^ 3

private noncomputable def Fb0 (x : ℝ) : ℝ :=
  6 * Real.rpow (1 + x ^ 2) (1 / 3) - 6 * Real.cos x - 5 * x ^ 2

private noncomputable def Fb1 (x : ℝ) : ℝ :=
  4 * x * Real.rpow (1 + x ^ 2) (-2 / 3) + 6 * Real.sin x - 10 * x

private noncomputable def Gb0 (x : ℝ) : ℝ :=
  Real.log (1 + x ^ 4)

private noncomputable def Gb1 (x : ℝ) : ℝ :=
  4 * x ^ 3 / (1 + x ^ 4)

private lemma hasDerivAt_Fa0 (x : ℝ) (hx : (1 : ℝ) + x ≠ 0) :
    HasDerivAt Fa0 (Fa1 x) x := by
  have hlin : HasDerivAt (fun y : ℝ => (1 : ℝ) + y) 1 x := by
    convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x) using 1
    ring
  have hlog : HasDerivAt (fun y : ℝ => 2 * Real.log (1 + y)) (2 / (1 + x)) x := by
    have hl : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      convert hlin.log hx using 1
    convert hl.const_mul 2 using 1
    ring
  have hsin' : HasDerivAt (fun y : ℝ => -2 * Real.sin y) (-2 * Real.cos x) x := by
    convert (Real.hasDerivAt_sin x).const_mul (-2 : ℝ) using 1
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    convert hasDerivAt_pow 2 x using 1
    ring
  have hsum := (hlog.add hsin').add hsq
  unfold Fa0 Fa1
  convert hsum using 1
  · ext y
    simp
    ring
  · ring

private lemma hasDerivAt_Fa1 (x : ℝ) (hx : (1 : ℝ) + x ≠ 0) :
    HasDerivAt Fa1 (Fa2 x) x := by
  have hlin : HasDerivAt (fun y : ℝ => (1 : ℝ) + y) 1 x := by
    convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x) using 1
    ring
  have hdiv : HasDerivAt (fun y : ℝ => 2 / (1 + y)) (-2 / (1 + x) ^ 2) x := by
    have h := (hasDerivAt_const x (2 : ℝ)).div hlin hx
    convert h using 1
    ring
  have hcos' : HasDerivAt (fun y : ℝ => -2 * Real.cos y) (2 * Real.sin x) x := by
    convert (Real.hasDerivAt_cos x).const_mul (-2 : ℝ) using 1
    ring
  have h2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    convert (hasDerivAt_id' x).const_mul (2 : ℝ) using 1
    ring
  have hsum := (hdiv.add hcos').add h2x
  unfold Fa1 Fa2
  convert hsum using 1
  ext y
  simp
  ring

private lemma hasDerivAt_Ga0 (x : ℝ) : HasDerivAt Ga0 (Ga1 x) x := by
  have h := (Real.hasDerivAt_sin x).pow 3
  unfold Ga0 Ga1
  convert h using 1

private lemma hasDerivAt_Ga1 (x : ℝ) : HasDerivAt Ga1 (Ga2 x) x := by
  have hsin2 : HasDerivAt (fun y : ℝ => Real.sin y ^ 2)
      (2 * Real.sin x * Real.cos x) x := by
    convert (Real.hasDerivAt_sin x).pow 2 using 1
    norm_num
  have hsc : HasDerivAt (fun y : ℝ => Real.sin y ^ 2 * Real.cos y)
      ((2 * Real.sin x * Real.cos x) * Real.cos x + Real.sin x ^ 2 * (-Real.sin x)) x := by
    convert hsin2.mul (Real.hasDerivAt_cos x) using 1
  have h3 := hsc.const_mul (3 : ℝ)
  unfold Ga1 Ga2
  convert h3 using 1
  · ext y
    ring
  · ring


private lemma hasDerivAt_rpow_one_add_sq (p x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.rpow (1 + y ^ 2) p)
      (p * Real.rpow (1 + x ^ 2) (p - 1) * (2 * x)) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    convert hasDerivAt_pow 2 x using 1
    ring
  have hbase : HasDerivAt (fun y : ℝ => (1 : ℝ) + y ^ 2) (2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add hsq using 1
    ring
  have hp : HasDerivAt (fun z : ℝ => Real.rpow z p)
      (p * Real.rpow (1 + x ^ 2) (p - 1)) (1 + x ^ 2) := by
    have h := Real.hasDerivAt_rpow_const (p := p) (x := 1 + x ^ 2)
      (Or.inl (by positivity : (1 : ℝ) + x ^ 2 ≠ 0))
    convert h using 1
  have hcomp := hp.comp x hbase
  convert hcomp using 1
  ext y
  simp

private lemma hasDerivAt_Fb0 (x : ℝ) : HasDerivAt Fb0 (Fb1 x) x := by
  have hrpow : HasDerivAt (fun y : ℝ => 6 * Real.rpow (1 + y ^ 2) (1 / 3))
      (6 * ((1 / 3 : ℝ) * Real.rpow (1 + x ^ 2) (1 / 3 - 1) * (2 * x))) x := by
    convert (hasDerivAt_rpow_one_add_sq (1 / 3 : ℝ) x).const_mul (6 : ℝ) using 1
  have hcos' : HasDerivAt (fun y : ℝ => -6 * Real.cos y) (6 * Real.sin x) x := by
    convert (Real.hasDerivAt_cos x).const_mul (-6 : ℝ) using 1
    ring
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    convert hasDerivAt_pow 2 x using 1
    ring
  have hsq' : HasDerivAt (fun y : ℝ => -5 * y ^ 2) (-10 * x) x := by
    convert hsq.const_mul (-5 : ℝ) using 1
    ring
  have hsum := (hrpow.add hcos').add hsq'
  unfold Fb0 Fb1
  convert hsum using 1
  · ext y
    simp
    ring
  · have hexp : (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) := by norm_num
    rw [hexp]
    ring_nf

private lemma hasDerivAt_Gb0 (x : ℝ) : HasDerivAt Gb0 (Gb1 x) x := by
  have h4 : HasDerivAt (fun y : ℝ => y ^ 4) (4 * x ^ 3) x := by
    convert hasDerivAt_pow 4 x using 1
  have hbase : HasDerivAt (fun y : ℝ => 1 + y ^ 4) (4 * x ^ 3) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add h4 using 1
    ring
  have hpos : 1 + x ^ 4 ≠ 0 := by positivity
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y ^ 4))
      ((4 * x ^ 3) / (1 + x ^ 4)) x := by
    convert hbase.log hpos using 1
  unfold Gb0 Gb1
  convert hlog using 1

private lemma tendsto_Fa1_div_Ga1 :
    Tendsto (fun x : ℝ => Fa1 x / Ga1 x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hnear : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      -(1 / 2 : ℝ) < x ∧ x < (1 / 2 : ℝ) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have h1 : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), -(1 / 2 : ℝ) < x :=
      Ioi_mem_nhds (by norm_num)
    have h2 : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), x < (1 / 2 : ℝ) :=
      Iio_mem_nhds (by norm_num)
    exact h1.and h2
  have hx_le_one : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), 1 + x ≠ 0 := by
    filter_upwards [hnear] with x hx
    linarith [hx.1]
  have hx_le_pi : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      -(Real.pi / 2) < x ∧ x < Real.pi / 2 := by
    filter_upwards [hnear] with x hx
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    constructor <;> linarith [hx.1, hx.2, hpi]
  have hsin_ne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), Real.sin x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, hnear] with x hx0 hx
    have hx0' : x ≠ 0 := by simpa using hx0
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hxpi1 : -Real.pi < x := by linarith [hx.1, hpi]
    have hxpi2 : x < Real.pi := by linarith [hx.2, hpi]
    intro hsin0
    exact hx0' ((Real.sin_eq_zero_iff_of_lt_of_lt hxpi1 hxpi2).mp hsin0)
  have hcos_pos : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), 0 < Real.cos x := by
    filter_upwards [hx_le_pi] with x hx
    exact Real.cos_pos_of_mem_Ioo hx
  have hden_cont : Continuous (fun x : ℝ => 2 * Real.cos x ^ 2 - Real.sin x ^ 2) := by
    fun_prop
  have hden0 : Tendsto (fun x : ℝ => 2 * Real.cos x ^ 2 - Real.sin x ^ 2)
      (𝓝 (0 : ℝ)) (𝓝 2) := by
    have h := hden_cont.tendsto 0
    norm_num at h
    exact h
  have hden_pos : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      0 < 2 * Real.cos x ^ 2 - Real.sin x ^ 2 := by
    exact hden0.mono_left nhdsWithin_le_nhds |>.eventually
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))
  have hGa2_ne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), Ga2 x ≠ 0 := by
    filter_upwards [hsin_ne, hden_pos] with x hs hd
    unfold Ga2
    have : 6 * Real.sin x * Real.cos x ^ 2 - 3 * Real.sin x ^ 3 =
        3 * (Real.sin x * (2 * Real.cos x ^ 2 - Real.sin x ^ 2)) := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hs (ne_of_gt hd))
  have hFa1_zero : Tendsto Fa1 (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hd : HasDerivAt Fa1 (Fa2 0) 0 := hasDerivAt_Fa1 0 (by norm_num)
    have ht : Tendsto Fa1 (𝓝[≠] (0 : ℝ)) (𝓝 (Fa1 0)) :=
      hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    convert ht using 1
    unfold Fa1
    norm_num
  have hGa1_zero : Tendsto Ga1 (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hd : HasDerivAt Ga1 (Ga2 0) 0 := hasDerivAt_Ga1 0
    have ht : Tendsto Ga1 (𝓝[≠] (0 : ℝ)) (𝓝 (Ga1 0)) :=
      hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    convert ht using 1
    unfold Ga1
    norm_num
  have hFa1' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), HasDerivAt Fa1 (Fa2 x) x := by
    filter_upwards [hx_le_one] with x hx
    exact hasDerivAt_Fa1 x hx
  have hGa1' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), HasDerivAt Ga1 (Ga2 x) x := by
    filter_upwards with x
    exact hasDerivAt_Ga1 x
  have hx_div_sin : Tendsto (fun x : ℝ => x / Real.sin x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hsin_pos_x : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
      Real.tendsto_sin_div_nhdsNE_zero
    have hinv : Tendsto (fun x : ℝ => (Real.sin x / x)⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      simpa using hsin_pos_x.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have heq : (fun x : ℝ => (Real.sin x / x)⁻¹) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => x / Real.sin x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      field_simp [hx0]
    exact Filter.Tendsto.congr' heq hinv
  have hfac : Tendsto (fun x : ℝ => (2 + x) / (1 + x) ^ 2 * (x / Real.sin x) + 1)
      (𝓝[≠] (0 : ℝ)) (𝓝 3) := by
    have h1 : Tendsto (fun x : ℝ => (2 + x) / (1 + x) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
      have hc : ContinuousAt (fun x : ℝ => (2 + x) / (1 + x) ^ 2) 0 := by
        apply ContinuousAt.div
        · fun_prop
        · fun_prop
        · norm_num
      have h : Tendsto (fun x : ℝ => (2 + x) / (1 + x) ^ 2) (𝓝[≠] (0 : ℝ))
          (𝓝 ((2 + (0 : ℝ)) / (1 + 0) ^ 2)) :=
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      convert h using 1
      norm_num
    have h := h1.mul hx_div_sin
    convert h.add (tendsto_const_nhds (x := (1 : ℝ))) using 1
    norm_num
  have hden_inv : Tendsto (fun x : ℝ => (2 * Real.cos x ^ 2 - Real.sin x ^ 2)⁻¹)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have ht := hden0.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    have h := ht.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have heq : (fun x : ℝ => Fa2 x / Ga2 x) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ => ((2 / 3 : ℝ) / (2 * Real.cos x ^ 2 - Real.sin x ^ 2)) *
        ((2 + x) / (1 + x) ^ 2 * (x / Real.sin x) + 1)) := by
    filter_upwards [self_mem_nhdsWithin, hsin_ne, hden_pos, hnear] with x hx0 hs hd hx
    have hx0' : x ≠ 0 := by simpa using hx0
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have hGa2_eq : Ga2 x =
        3 * Real.sin x * (2 * Real.cos x ^ 2 - Real.sin x ^ 2) := by
      unfold Ga2
      ring
    have hFa2_eq : Fa2 x =
        2 * ((2 + x) / (1 + x) ^ 2 * x + Real.sin x) := by
      unfold Fa2
      field_simp [h1x]
      ring
    rw [hFa2_eq, hGa2_eq]
    field_simp [hx0', hs, ne_of_gt hd, h1x]
  have hlim2 : Tendsto (fun x : ℝ => Fa2 x / Ga2 x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have hq : Tendsto (fun x : ℝ => (2 / 3 : ℝ) /
          (2 * Real.cos x ^ 2 - Real.sin x ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 ((2 / 3 : ℝ) / 2)) := by
      have := (tendsto_const_nhds (x := (2 / 3 : ℝ)) :
        Tendsto (fun _ : ℝ => (2 / 3 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 (2 / 3 : ℝ)))
      exact this.div (hden0.mono_left nhdsWithin_le_nhds) (by norm_num)
    have hprod := hq.mul hfac
    norm_num at hprod ⊢
    exact Filter.Tendsto.congr' heq.symm hprod
  exact HasDerivAt.lhopital_zero_nhdsNE hFa1' hGa1' hGa2_ne hFa1_zero hGa1_zero hlim2

theorem p3_a : p3_a_stmt := by
  have hnear : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      -(1 / 2 : ℝ) < x ∧ x < (1 / 2 : ℝ) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have h1 : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), -(1 / 2 : ℝ) < x :=
      Ioi_mem_nhds (by norm_num)
    have h2 : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), x < (1 / 2 : ℝ) :=
      Iio_mem_nhds (by norm_num)
    exact h1.and h2
  have hx_le_pi : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      -(Real.pi / 2) < x ∧ x < Real.pi / 2 := by
    filter_upwards [hnear] with x hx
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    constructor <;> linarith [hx.1, hx.2, hpi]
  have hsin_ne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), Real.sin x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, hnear] with x hx0 hx
    have hx0' : x ≠ 0 := by simpa using hx0
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hxpi1 : -Real.pi < x := by linarith [hx.1, hpi]
    have hxpi2 : x < Real.pi := by linarith [hx.2, hpi]
    intro hsin0
    exact hx0' ((Real.sin_eq_zero_iff_of_lt_of_lt hxpi1 hxpi2).mp hsin0)
  have hcos_pos : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), 0 < Real.cos x := by
    filter_upwards [hx_le_pi] with x hx
    exact Real.cos_pos_of_mem_Ioo hx
  have hGa1_ne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), Ga1 x ≠ 0 := by
    filter_upwards [hsin_ne, hcos_pos] with x hs hc
    unfold Ga1
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)) (ne_of_gt hc)
  have hFa0_zero : Tendsto Fa0 (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hd : HasDerivAt Fa0 (Fa1 0) 0 := hasDerivAt_Fa0 0 (by norm_num)
    have ht : Tendsto Fa0 (𝓝[≠] (0 : ℝ)) (𝓝 (Fa0 0)) :=
      hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    convert ht using 1
    unfold Fa0
    norm_num
  have hGa0_zero : Tendsto Ga0 (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hd : HasDerivAt Ga0 (Ga1 0) 0 := hasDerivAt_Ga0 0
    have ht : Tendsto Ga0 (𝓝[≠] (0 : ℝ)) (𝓝 (Ga0 0)) :=
      hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    convert ht using 1
    unfold Ga0
    norm_num
  have hFa0' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), HasDerivAt Fa0 (Fa1 x) x := by
    filter_upwards [hnear] with x hx
    apply hasDerivAt_Fa0
    linarith [hx.1]
  have hGa0' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), HasDerivAt Ga0 (Ga1 x) x := by
    filter_upwards with x
    exact hasDerivAt_Ga0 x
  have hlim0 : Tendsto (fun x : ℝ => Fa0 x / Ga0 x) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    HasDerivAt.lhopital_zero_nhdsNE hFa0' hGa0' hGa1_ne hFa0_zero hGa0_zero
      tendsto_Fa1_div_Ga1
  convert hlim0 using 1
  ext x
  unfold Fa0 Ga0
  rfl

private lemma tendsto_neg_cos_div_six :
    Tendsto (fun x : ℝ => (-Real.cos x) / 6) (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 6)) := by
  have hc : Continuous (fun x : ℝ => (-Real.cos x) / 6) := by fun_prop
  have h := hc.tendsto 0
  have h' : Tendsto (fun x : ℝ => (-Real.cos x) / 6) (𝓝[≠] (0 : ℝ))
      (𝓝 ((-Real.cos 0) / 6)) :=
    h.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  simpa [Real.cos_zero] using h'

private lemma tendsto_sin_sub_id_div_cube :
    Tendsto (fun x : ℝ => (Real.sin x - x) / x ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 6)) := by
  have h3 : Tendsto (fun x : ℝ => (-Real.cos x) / 6) (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 6)) :=
    tendsto_neg_cos_div_six
  have hf2' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => -Real.sin y) (-Real.cos x) x := by
    filter_upwards with x
    convert (Real.hasDerivAt_sin x).neg using 1
  have hg2' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => 6 * y) 6 x := by
    filter_upwards with x
    convert (hasDerivAt_id' x).const_mul (6 : ℝ) using 1
    ring
  have hf2_0 : Tendsto (fun y : ℝ => -Real.sin y) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => -Real.sin y) 0 := by fun_prop
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  have hg2_0 : Tendsto (fun y : ℝ => 6 * y) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => 6 * y) 0 := by fun_prop
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  have hg3_ne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), (6 : ℝ) ≠ 0 :=
    Filter.Eventually.of_forall (by norm_num)
  have h2 : Tendsto (fun x : ℝ => (-Real.sin x) / (6 * x)) (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 6)) :=
    HasDerivAt.lhopital_zero_nhdsNE hf2' hg2' hg3_ne hf2_0 hg2_0 h3
  have hf1' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => Real.cos y - 1) (-Real.sin x) x := by
    filter_upwards with x
    convert (Real.hasDerivAt_cos x).sub_const 1 using 1
  have hg1' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => 3 * y ^ 2) (6 * x) x := by
    filter_upwards with x
    convert (hasDerivAt_pow 2 x).const_mul (3 : ℝ) using 1
    ring
  have hg2_ne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), (6 * x) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    exact mul_ne_zero (by norm_num) hx0
  have hf1_0 : Tendsto (fun y : ℝ => Real.cos y - 1) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => Real.cos y - 1) 0 := by fun_prop
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa [Real.cos_zero] using h
  have hg1_0 : Tendsto (fun y : ℝ => 3 * y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => 3 * y ^ 2) 0 := by fun_prop
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  have h1 : Tendsto (fun x : ℝ => (Real.cos x - 1) / (3 * x ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 6)) :=
    HasDerivAt.lhopital_zero_nhdsNE hf1' hg1' hg2_ne hf1_0 hg1_0 h2
  have hf0' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => Real.sin y - y) (Real.cos x - 1) x := by
    filter_upwards with x
    convert (Real.hasDerivAt_sin x).sub (hasDerivAt_id' x) using 1
  have hg0' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    filter_upwards with x
    convert hasDerivAt_pow 3 x using 1
  have hg1_ne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), (3 * x ^ 2) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)
  have hf0_0 : Tendsto (fun y : ℝ => Real.sin y - y) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => Real.sin y - y) 0 := by fun_prop
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  have hg0_0 : Tendsto (fun y : ℝ => y ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => y ^ 3) 0 := by fun_prop
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  exact HasDerivAt.lhopital_zero_nhdsNE hf0' hg0' hg1_ne hf0_0 hg0_0 h1

private lemma tendsto_rpow_taylor :
    Tendsto (fun x : ℝ => (Real.rpow (1 + x ^ 2) (-2 / 3) - 1) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-2 / 3)) := by
  have hrpow_cont : Tendsto (fun x : ℝ => Real.rpow (1 + x ^ 2) (-(5 / 3) : ℝ))
      (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hinner : Tendsto (fun x : ℝ => (1 : ℝ) + x ^ 2) (𝓝 (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ => (1 : ℝ) + x ^ 2) := by fun_prop
      have h := hc.tendsto 0
      simpa using h
    have hp : ContinuousAt (fun z : ℝ => Real.rpow z (-(5 / 3) : ℝ)) 1 :=
      Real.continuousAt_rpow_const (1 : ℝ) (-(5 / 3) : ℝ) (Or.inl one_ne_zero)
    have h := hp.tendsto.comp hinner
    simpa [Function.comp_def, Real.one_rpow] using h
  have hdivlim : Tendsto (fun x : ℝ => ((-2 / 3 : ℝ) *
      Real.rpow (1 + x ^ 2) (-(5 / 3) : ℝ) * (2 * x)) / (2 * x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-2 / 3)) := by
    have hprod : Tendsto (fun x : ℝ => (-2 / 3 : ℝ) * Real.rpow (1 + x ^ 2) (-(5 / 3) : ℝ))
        (𝓝[≠] (0 : ℝ)) (𝓝 ((-2 / 3 : ℝ) * 1)) := by
      exact (tendsto_const_nhds (x := (-2 / 3 : ℝ))).mul
        (hrpow_cont.mono_left nhdsWithin_le_nhds)
    have heq : (fun x : ℝ => ((-2 / 3 : ℝ) *
        Real.rpow (1 + x ^ 2) (-(5 / 3) : ℝ) * (2 * x)) / (2 * x))
        =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => (-2 / 3 : ℝ) * Real.rpow (1 + x ^ 2) (-(5 / 3) : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      field_simp [hx0]
    have h := Filter.Tendsto.congr' heq.symm hprod
    simpa [mul_one] using h
  have hf' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => Real.rpow (1 + y ^ 2) (-2 / 3) - 1)
        ((-2 / 3 : ℝ) * Real.rpow (1 + x ^ 2) (-(5 / 3) : ℝ) * (2 * x)) x := by
    filter_upwards with x
    convert (hasDerivAt_rpow_one_add_sq (-2 / 3 : ℝ) x).sub_const 1 using 1
    have hexp : (-(2 : ℝ) / 3 - 1) = -(5 / 3 : ℝ) := by norm_num
    rw [hexp]
  have hg' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    filter_upwards with x
    convert hasDerivAt_pow 2 x using 1
    ring
  have hg_ne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), (2 * x) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    exact mul_ne_zero (by norm_num) hx0
  have hf_zero : Tendsto (fun y : ℝ => Real.rpow (1 + y ^ 2) (-2 / 3) - 1)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcont : Tendsto (fun y : ℝ => Real.rpow (1 + y ^ 2) (-2 / 3))
        (𝓝 (0 : ℝ)) (𝓝 1) := by
      have hinner : Tendsto (fun x : ℝ => (1 : ℝ) + x ^ 2) (𝓝 (0 : ℝ)) (𝓝 1) := by
        have hc : Continuous (fun x : ℝ => (1 : ℝ) + x ^ 2) := by fun_prop
        have h := hc.tendsto 0
        simpa using h
      have hp : ContinuousAt (fun z : ℝ => Real.rpow z (-2 / 3 : ℝ)) 1 :=
        Real.continuousAt_rpow_const (1 : ℝ) (-2 / 3 : ℝ) (Or.inl one_ne_zero)
      have h := hp.tendsto.comp hinner
      simpa [Function.comp_def, Real.one_rpow] using h
    have hsub : Tendsto (fun y : ℝ => Real.rpow (1 + y ^ 2) (-2 / 3) - 1)
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 - 1)) :=
      (hcont.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using hsub
  have hg_zero : Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => y ^ 2) 0 := by fun_prop
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h
  exact HasDerivAt.lhopital_zero_nhdsNE hf' hg' hg_ne hf_zero hg_zero hdivlim

private lemma tendsto_Fb1_div_Gb1 :
    Tendsto (fun x : ℝ => Fb1 x / Gb1 x) (𝓝[≠] (0 : ℝ)) (𝓝 (-11 / 12)) := by
  have hsin_div_tay : Tendsto (fun x : ℝ => (Real.sin x / x - 1) / x ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-1 / 6)) := by
    have heq : (fun x : ℝ => (Real.sin x / x - 1) / x ^ 2) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun x : ℝ => (Real.sin x - x) / x ^ 3) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      field_simp [hx0]
    exact Filter.Tendsto.congr' heq.symm tendsto_sin_sub_id_div_cube
  have hpoly : Tendsto (fun x : ℝ => (1 + x ^ 4) / 4) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 4)) := by
    have hc : Continuous (fun x : ℝ => (1 + x ^ 4) / 4) := by fun_prop
    have h := hc.tendsto 0
    have h' : Tendsto (fun x : ℝ => (1 + x ^ 4) / 4) (𝓝[≠] (0 : ℝ))
        (𝓝 ((1 + (0 : ℝ) ^ 4) / 4)) :=
      h.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    simpa using h'
  have hbracket : Tendsto
      (fun x : ℝ => 4 * ((Real.rpow (1 + x ^ 2) (-2 / 3) - 1) / x ^ 2) +
        6 * ((Real.sin x / x - 1) / x ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-11 / 3)) := by
    have h4 := tendsto_rpow_taylor.const_mul 4
    have h6 := hsin_div_tay.const_mul 6
    have h := h4.add h6
    norm_num at h ⊢
    exact h
  have hprod : Tendsto
      (fun x : ℝ => (1 + x ^ 4) / 4 *
        (4 * ((Real.rpow (1 + x ^ 2) (-2 / 3) - 1) / x ^ 2) +
          6 * ((Real.sin x / x - 1) / x ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 4 * (-11 / 3))) :=
    hpoly.mul hbracket
  have hprod' : Tendsto
      (fun x : ℝ => (1 + x ^ 4) / 4 *
        (4 * ((Real.rpow (1 + x ^ 2) (-2 / 3) - 1) / x ^ 2) +
          6 * ((Real.sin x / x - 1) / x ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-11 / 12)) := by
    convert hprod using 1
    norm_num
  have heq : (fun x : ℝ => Fb1 x / Gb1 x) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun x : ℝ => (1 + x ^ 4) / 4 *
        (4 * ((Real.rpow (1 + x ^ 2) (-2 / 3) - 1) / x ^ 2) +
          6 * ((Real.sin x / x - 1) / x ^ 2))) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    have hden : 1 + x ^ 4 ≠ 0 := by positivity
    unfold Fb1 Gb1
    field_simp [hx0, hden]
    ring
  exact Filter.Tendsto.congr' heq.symm hprod'

theorem p3_b : p3_b_stmt := by
  unfold p3_b_stmt
  have hFb0' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), HasDerivAt Fb0 (Fb1 x) x := by
    filter_upwards with x
    exact hasDerivAt_Fb0 x
  have hGb0' : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), HasDerivAt Gb0 (Gb1 x) x := by
    filter_upwards with x
    exact hasDerivAt_Gb0 x
  have hGb1_ne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), Gb1 x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    unfold Gb1
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx0)) (by positivity)
  have hFb0_zero : Tendsto Fb0 (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hd : HasDerivAt Fb0 (Fb1 0) 0 := hasDerivAt_Fb0 0
    have ht : Tendsto Fb0 (𝓝[≠] (0 : ℝ)) (𝓝 (Fb0 0)) :=
      hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    convert ht using 1
    unfold Fb0
    simp [Real.one_rpow]
  have hGb0_zero : Tendsto Gb0 (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hd : HasDerivAt Gb0 (Gb1 0) 0 := hasDerivAt_Gb0 0
    have ht : Tendsto Gb0 (𝓝[≠] (0 : ℝ)) (𝓝 (Gb0 0)) :=
      hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    convert ht using 1
    unfold Gb0
    simp
  exact HasDerivAt.lhopital_zero_nhdsNE hFb0' hGb0' hGb1_ne hFb0_zero hGb0_zero
    tendsto_Fb1_div_Gb1

theorem p3 : p3_stmt := ⟨p3_a, p3_b⟩

end

end awesome_exams.ma101a.final.y2021_fall.p3

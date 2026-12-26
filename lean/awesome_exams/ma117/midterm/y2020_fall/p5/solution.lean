module

public import awesome_exams.ma117.midterm.y2020_fall.p5.statement
import Mathlib.Tactic.Lemma
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.ModuleTopology


set_option linter.style.header false
set_option linter.dupNamespace false

open Filter Topology
namespace awesome_exams.ma117.midterm.y2020_fall.p5

public section

private noncomputable def g (x : ℝ) : ℝ := -x - 1 - 2 / x

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma one_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

private lemma sqrt2_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma f5_eq_g (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : f5 x = g x := by
  unfold f5 g
  have hden : x - x ^ 2 ≠ 0 := by
    have h : x - x ^ 2 = x * (1 - x) := by ring
    rw [h]
    exact mul_ne_zero hx0 (sub_ne_zero.mpr (Ne.symm hx1))
  field_simp [hx0, hden]
  ring

private lemma deriv_g (x : ℝ) (hx0 : x ≠ 0) : deriv g x = -1 + 2 / x ^ 2 := by
  have h1 : HasDerivAt (fun y : ℝ => -y - 1) (-1) x := by
    have h := ((hasDerivAt_id' (x := x)).neg).sub (hasDerivAt_const x (1 : ℝ))
    convert h using 1
    ring
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
  have h2 : HasDerivAt (fun y : ℝ => -(2 * y⁻¹)) (2 * (x ^ 2)⁻¹) x := by
    have h := (hinv.const_mul (2 : ℝ)).neg
    convert h using 1
    ring
  have hg : HasDerivAt g (-1 + 2 / x ^ 2) x := by
    have hsum := h1.add h2
    convert hsum using 1
    · funext y
      simp [g, div_eq_mul_inv]
      ring
    · simp only [div_eq_mul_inv]
  exact hg.deriv

private lemma deriv2_g (x : ℝ) (hx0 : x ≠ 0) : deriv (deriv g) x = -4 / x ^ 3 := by
  let h : ℝ → ℝ := fun y => -1 + 2 / y ^ 2
  have heq : deriv g =ᶠ[𝓝 x] h := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    exact deriv_g y hy
  have hh : HasDerivAt h (-4 / x ^ 3) x := by
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hsqne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    have hinv : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x := hp.inv hsqne
    have hmul : HasDerivAt (fun y : ℝ => 2 * (y ^ 2)⁻¹) (2 * (-(2 * x) / (x ^ 2) ^ 2)) x :=
      hinv.const_mul 2
    have hconst : HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 x := hasDerivAt_const x (-1)
    have hsum := hconst.add hmul
    convert hsum using 1
    · funext y
      simp [h, div_eq_mul_inv]
    · field_simp [hx0]
      ring
  rw [heq.deriv_eq, hh.deriv]

private lemma f5_val_neg_sqrt2 : f5 (-Real.sqrt 2) = 2 * Real.sqrt 2 - 1 := by
  have h0 : (-Real.sqrt 2) ≠ 0 := by linarith [one_lt_sqrt2]
  have h1 : (-Real.sqrt 2) ≠ 1 := by linarith [one_lt_sqrt2]
  rw [f5_eq_g (-Real.sqrt 2) h0 h1]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by linarith [one_lt_sqrt2]
  have hdiv : (2 : ℝ) / (-Real.sqrt 2) = -Real.sqrt 2 := by
    field_simp [hsqrt_ne]
    nlinarith [sqrt2_sq]
  simp only [g]
  rw [hdiv]
  ring

private lemma f5_val_pos_sqrt2 : f5 (Real.sqrt 2) = -2 * Real.sqrt 2 - 1 := by
  have h0 : Real.sqrt 2 ≠ 0 := by linarith [one_lt_sqrt2]
  have h1 : Real.sqrt 2 ≠ 1 := by linarith [one_lt_sqrt2]
  rw [f5_eq_g (Real.sqrt 2) h0 h1]
  have hdiv : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    field_simp [h0]
    nlinarith [sqrt2_sq]
  simp only [g]
  rw [hdiv]
  ring

private lemma isLocalMin_f5_neg_sqrt2 : IsLocalMin f5 (-Real.sqrt 2) := by
  unfold IsLocalMin IsMinFilter
  filter_upwards [isOpen_Ioo.mem_nhds (show (-Real.sqrt 2) ∈ Set.Ioo (-2 : ℝ) (-1) by
    constructor
    · linarith [sqrt2_lt_two]
    · linarith [one_lt_sqrt2])] with x hx
  have hxneg : x < 0 := by linarith [hx.2]
  have hx0 : x ≠ 0 := ne_of_lt hxneg
  have hx1 : x ≠ 1 := by linarith
  have hfx : f5 x = -x - 1 - 2 / x := f5_eq_g x hx0 hx1
  have hkey : f5 x - f5 (-Real.sqrt 2) = -(x + Real.sqrt 2) ^ 2 / x := by
    rw [hfx, f5_val_neg_sqrt2]
    field_simp [hx0]
    nlinarith [sqrt2_sq]
  have hnonneg : 0 ≤ -(x + Real.sqrt 2) ^ 2 / x :=
    div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) (le_of_lt hxneg)
  linarith

private lemma isLocalMax_f5_pos_sqrt2 : IsLocalMax f5 (Real.sqrt 2) := by
  unfold IsLocalMax IsMaxFilter
  filter_upwards [isOpen_Ioo.mem_nhds (show (Real.sqrt 2) ∈ Set.Ioo (1 : ℝ) 2 by
    constructor
    · exact one_lt_sqrt2
    · exact sqrt2_lt_two)] with x hx
  have hxpos : 0 < x := by linarith [hx.1]
  have hx0 : x ≠ 0 := ne_of_gt hxpos
  have hx1 : x ≠ 1 := by linarith [hx.1]
  have hfx : f5 x = -x - 1 - 2 / x := f5_eq_g x hx0 hx1
  have hkey : f5 x - f5 (Real.sqrt 2) = -(x - Real.sqrt 2) ^ 2 / x := by
    rw [hfx, f5_val_pos_sqrt2]
    field_simp [hx0]
    nlinarith [sqrt2_sq]
  have hnonpos : -(x - Real.sqrt 2) ^ 2 / x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (le_of_lt hxpos)
  linarith

private lemma f5_deriv2_ne_zero :
    ∀ x : ℝ, x ≠ 0 → x ≠ 1 → deriv (deriv f5) x ≠ 0 := by
  intro x hx0 hx1
  have heq : f5 =ᶠ[𝓝 x] g := by
    filter_upwards [eventually_ne_nhds hx0, eventually_ne_nhds hx1] with y hy0 hy1
    exact f5_eq_g y hy0 hy1
  have heq2 : deriv (deriv f5) x = deriv (deriv g) x := (heq.deriv).deriv_eq
  rw [heq2, deriv2_g x hx0]
  exact div_ne_zero (by norm_num : (-4 : ℝ) ≠ 0) (pow_ne_zero 3 hx0)

theorem p5_1 : p5_1_stmt := by
  unfold p5_1_stmt
  exact ⟨⟨isLocalMin_f5_neg_sqrt2, f5_val_neg_sqrt2⟩,
    ⟨isLocalMax_f5_pos_sqrt2, f5_val_pos_sqrt2⟩, f5_deriv2_ne_zero⟩

private lemma eventually_f5_eq_g_atTop : f5 =ᶠ[atTop] g := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact f5_eq_g x (by linarith) (by linarith)

private lemma eventually_f5_eq_g_atBot : f5 =ᶠ[atBot] g := by
  filter_upwards [eventually_le_atBot (-2 : ℝ)] with x hx
  exact f5_eq_g x (by linarith) (by linarith)

private lemma tendsto_g_atTop_atBot : Tendsto g atTop atBot := by
  have hconst : Tendsto (fun _ : ℝ => (-1 : ℝ)) atTop (𝓝 (-1)) := tendsto_const_nhds
  have hnegx : Tendsto (fun x : ℝ => -x) atTop atBot :=
    tendsto_neg_atBot_iff.2 tendsto_id
  have hlin : Tendsto (fun x : ℝ => -x - 1) atTop atBot := by
    have h := hnegx.atBot_add hconst
    simpa [sub_eq_add_neg] using h
  have hsmall : Tendsto (fun x : ℝ => (-2) * x⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-2 : ℝ)
    simpa using h
  refine Filter.Tendsto.congr' ?_ (hlin.atBot_add hsmall)
  filter_upwards with x
  simp only [g, div_eq_mul_inv]
  ring

private lemma tendsto_g_atBot_atTop : Tendsto g atBot atTop := by
  have hconst : Tendsto (fun _ : ℝ => (-1 : ℝ)) atBot (𝓝 (-1)) := tendsto_const_nhds
  have hnegx : Tendsto (fun x : ℝ => -x) atBot atTop :=
    tendsto_neg_atTop_iff.2 tendsto_id
  have hlin : Tendsto (fun x : ℝ => -x - 1) atBot atTop := by
    have h := hnegx.atTop_add hconst
    simpa [sub_eq_add_neg] using h
  have hsmall : Tendsto (fun x : ℝ => (-2) * x⁻¹) atBot (𝓝 0) := by
    have h := (tendsto_inv_atBot_zero (𝕜 := ℝ)).const_mul (-2 : ℝ)
    simpa using h
  refine Filter.Tendsto.congr' ?_ (hlin.atTop_add hsmall)
  filter_upwards with x
  simp only [g, div_eq_mul_inv]
  ring

private lemma tendsto_f5_nhdsLT_zero : Tendsto f5 (𝓝[<] (0 : ℝ)) atTop := by
  have hx0 : Tendsto (fun x : ℝ => x) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hconst : Tendsto (fun _ : ℝ => (-1 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 (-1)) :=
    tendsto_const_nhds
  have hlin : Tendsto (fun x : ℝ => -x - 1) (𝓝[<] (0 : ℝ)) (𝓝 (-1)) := by
    have h := hx0.neg.sub_const (1 : ℝ)
    simpa using h
  have hsmall : Tendsto (fun x : ℝ => (-2) * x⁻¹) (𝓝[<] (0 : ℝ)) atTop :=
    (tendsto_const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).2
      (tendsto_inv_nhdsLT_zero (𝕜 := ℝ))
  have hg : Tendsto g (𝓝[<] (0 : ℝ)) atTop := by
    refine Filter.Tendsto.congr' ?_ (hlin.add_atTop hsmall)
    filter_upwards with x
    simp only [g, div_eq_mul_inv]
    ring
  refine Filter.Tendsto.congr' ?_ hg
  filter_upwards [self_mem_nhdsWithin,
    eventually_ne_nhdsWithin (by norm_num : (0 : ℝ) ≠ 1)] with x hx hx1
  have hx0' : x ≠ 0 := ne_of_lt hx
  exact (f5_eq_g x hx0' hx1).symm

private lemma tendsto_f5_nhdsGT_zero : Tendsto f5 (𝓝[>] (0 : ℝ)) atBot := by
  have hx0 : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hconst : Tendsto (fun _ : ℝ => (-1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) :=
    tendsto_const_nhds
  have hlin : Tendsto (fun x : ℝ => -x - 1) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    have h := hx0.neg.sub_const (1 : ℝ)
    simpa using h
  have hsmall : Tendsto (fun x : ℝ => (-2) * x⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
    (tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).2
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hg : Tendsto g (𝓝[>] (0 : ℝ)) atBot := by
    refine Filter.Tendsto.congr' ?_ (hlin.add_atBot hsmall)
    filter_upwards with x
    simp only [g, div_eq_mul_inv]
    ring
  refine Filter.Tendsto.congr' ?_ hg
  filter_upwards [self_mem_nhdsWithin,
    eventually_ne_nhdsWithin (by norm_num : (0 : ℝ) ≠ 1)] with x hx hx1
  have hx0' : x ≠ 0 := ne_of_gt hx
  exact (f5_eq_g x hx0' hx1).symm

private lemma not_tendsto_f5_atTop : ¬ ∃ L : ℝ, Tendsto f5 atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hgL : Tendsto g atTop (𝓝 L) := Filter.Tendsto.congr' eventually_f5_eq_g_atTop hL
  exact (not_tendsto_nhds_of_tendsto_atBot tendsto_g_atTop_atBot L) hgL

private lemma not_tendsto_f5_atBot : ¬ ∃ L : ℝ, Tendsto f5 atBot (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hgL : Tendsto g atBot (𝓝 L) := Filter.Tendsto.congr' eventually_f5_eq_g_atBot hL
  exact (not_tendsto_nhds_of_tendsto_atTop tendsto_g_atBot_atTop L) hgL

theorem p5_2 : p5_2_stmt := by
  unfold p5_2_stmt
  refine ⟨⟨tendsto_f5_nhdsLT_zero, tendsto_f5_nhdsGT_zero⟩,
    ⟨not_tendsto_f5_atTop, not_tendsto_f5_atBot⟩, ⟨?_, ?_⟩⟩
  · have hsmall : Tendsto (fun x : ℝ => (-2) * x⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-2 : ℝ)
      simpa using h
    refine Filter.Tendsto.congr' ?_ hsmall
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [f5_eq_g x (by linarith) (by linarith)]
    simp only [g, div_eq_mul_inv]
    ring
  · have hsmall : Tendsto (fun x : ℝ => (-2) * x⁻¹) atBot (𝓝 0) := by
      have h := (tendsto_inv_atBot_zero (𝕜 := ℝ)).const_mul (-2 : ℝ)
      simpa using h
    refine Filter.Tendsto.congr' ?_ hsmall
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with x hx
    rw [f5_eq_g x (by linarith) (by linarith)]
    simp only [g, div_eq_mul_inv]
    ring

end

end awesome_exams.ma117.midterm.y2020_fall.p5

module

public import awesome_exams.ma117.final.y2018_fall.p17.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Order.CompletePartialOrder
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p17

open Filter
open scoped Topology

public section

private lemma hasDerivAt_fam (C x : ℝ) (hx : x ≠ 0)
    (hwpos : 0 < 2 / (5 * x) + C * x ^ 4) :
    HasDerivAt (fam C) (rhs x (fam C x)) x := by
  let w : ℝ → ℝ := fun t => 2 / (5 * t) + C * t ^ 4
  have hwpos' : 0 < w x := hwpos
  have hden : HasDerivAt (fun t : ℝ => 5 * t) 5 x := by
    simpa using (hasDerivAt_id x).const_mul (5 : ℝ)
  have h5x : 5 * x ≠ 0 := mul_ne_zero (by norm_num) hx
  have h1a := (hasDerivAt_const x (2 : ℝ)).div hden h5x
  have h1b : HasDerivAt (fun t : ℝ => 2 / (5 * t)) (-(2 / (5 * x ^ 2))) x := by
    have hval : (0 * (5 * x) - 2 * 5) / (5 * x) ^ 2 = -(2 / (5 * x ^ 2)) := by
      field_simp [hx]
      ring
    have hfun : ((fun _ : ℝ => (2 : ℝ)) / fun t : ℝ => 5 * t) =
        fun t : ℝ => 2 / (5 * t) := by
      funext t
      simp [Pi.div_apply]
    rw [hfun, hval] at h1a
    exact h1a
  have hp4 := hasDerivAt_pow 4 x
  have h2a := hp4.const_mul C
  have h2b : HasDerivAt (fun t : ℝ => C * t ^ 4) (4 * C * x ^ 3) x := by
    convert h2a using 1
    ring
  have hw0 := h1b.add h2b
  have hw : HasDerivAt w (-(2 / (5 * x ^ 2)) + 4 * C * x ^ 3) x := by
    dsimp [w]
    convert hw0 using 1
  have hsqrt := hw.sqrt hwpos'.ne'
  have hsqrtpos : 0 < Real.sqrt (w x) := Real.sqrt_pos.mpr hwpos'
  have hinv0 := hsqrt.inv hsqrtpos.ne'
  have hfam_fun : ((fun t : ℝ => Real.sqrt (w t))⁻¹) = fam C := by
    funext t
    unfold fam w
    rw [Pi.inv_apply, one_div]
  rw [hfam_fun] at hinv0
  convert hinv0 using 1
  set s : ℝ := Real.sqrt (w x) with hs
  have hs2 : s ^ 2 = w x := Real.sq_sqrt hwpos'.le
  have hsne : s ≠ 0 := hsqrtpos.ne'
  unfold rhs fam
  rw [show Real.sqrt (w x) = s from hs.symm]
  field_simp [hx, hsne]
  rw [hs2]
  unfold w
  field_simp [hx]
  ring

private lemma zero_solves (I : Set ℝ) : SolvesODE I (fun _ : ℝ => 0) := by
  intro x _
  have h := hasDerivAt_const x (0 : ℝ)
  simpa [rhs] using h

private lemma fam_solves (I : Set ℝ) (h0 : (0 : ℝ) ∉ I) (C : ℝ) (hpos : PositiveRadicand I C) :
    SolvesODE I (fam C) ∧ SolvesODE I (fun x : ℝ => -fam C x) := by
  constructor
  · intro x hx
    have hxne : x ≠ 0 := fun h => h0 (h ▸ hx)
    exact hasDerivAt_fam C x hxne (hpos x hx)
  · intro x hx
    have hxne : x ≠ 0 := fun h => h0 (h ▸ hx)
    have hf := hasDerivAt_fam C x hxne (hpos x hx)
    have hneg := hf.neg
    convert hneg using 1
    unfold rhs
    ring

private lemma rhs_lipschitz_local (x0 : ℝ) (hx0 : x0 ≠ 0) :
    ∃ K : NNReal, ∀ᶠ t in 𝓝 x0, LipschitzOnWith K (rhs t) (Set.Icc (-1 : ℝ) 1) := by
  set a : ℝ := |x0| with ha_def
  have hapos : 0 < a := abs_pos.mpr hx0
  let K : NNReal := ⟨(4 * (3 + 4 * a) / a ^ 2 : ℝ), by positivity⟩
  refine ⟨K, ?_⟩
  have hwin : Set.Ioo (x0 - a / 2) (x0 + a / 2) ∈ 𝓝 x0 :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hwin] with t ht
  have hdiff : |t - x0| < a / 2 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htabs_lo : a / 2 < |t| := by
    have htri : |x0| - |t| ≤ |x0 - t| := abs_sub_abs_le_abs_sub x0 t
    rw [abs_sub_comm] at htri
    linarith [ha_def]
  have htabs_hi : |t| < 2 * a := by
    have htri : |t| ≤ |t - x0| + |x0| := by
      have := abs_add_le (t - x0) x0
      simpa using this
    linarith [ha_def]
  have htne : t ≠ 0 := abs_pos.mp (by linarith)
  have hderiv : ∀ u : ℝ, HasDerivAt (rhs t) ((3 * u ^ 2 - 2 * t) / t ^ 2) u := by
    intro u
    unfold rhs
    have h1 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * u ^ 2) u := by
      have h := hasDerivAt_pow 3 u
      convert h using 1
    have h2 : HasDerivAt (fun z : ℝ => 2 * t * z) (2 * t) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * t)
    have hnum0 := h1.sub h2
    have hnum : HasDerivAt (fun z : ℝ => z ^ 3 - 2 * t * z) (3 * u ^ 2 - 2 * t) u := by
      convert hnum0 using 1
    have h := hnum.div_const (t ^ 2)
    convert h using 1
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Set.Icc (-1 : ℝ) 1)
    (f := rhs t) (C := K)
  · intro u _
    exact (hderiv u).differentiableAt
  · intro u hu
    have hder : deriv (rhs t) u = (3 * u ^ 2 - 2 * t) / t ^ 2 := (hderiv u).deriv
    rw [hder, ← NNReal.coe_le_coe]
    have hu1 : -1 ≤ u := hu.1
    have hu2 : u ≤ 1 := hu.2
    have hK : (K : ℝ) = 4 * (3 + 4 * a) / a ^ 2 := rfl
    have hpow : (0 : ℝ) < t ^ 2 := sq_pos_of_ne_zero htne
    rw [hK, coe_nnNorm, Real.norm_eq_abs, abs_div, abs_of_pos hpow]
    have ha4 : 0 < a ^ 2 / 4 := by positivity
    have ht2 : a ^ 2 / 4 ≤ t ^ 2 := by
      have hsq : (a / 2) ^ 2 ≤ |t| ^ 2 := by nlinarith
      rw [sq_abs] at hsq
      linarith
    have hu2le : u ^ 2 ≤ 1 := by nlinarith
    have hnumabs : |3 * u ^ 2 - 2 * t| ≤ 3 + 4 * a := by
      have htri : |3 * u ^ 2 - 2 * t| ≤ |3 * u ^ 2| + |2 * t| := abs_sub _ _
      have h3u : |3 * u ^ 2| = 3 * u ^ 2 := abs_of_nonneg (by positivity)
      have h2t : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hstep1 : |3 * u ^ 2 - 2 * t| / t ^ 2 ≤ (3 + 4 * a) / t ^ 2 :=
      div_le_div_of_nonneg_right hnumabs hpow.le
    have hstep2 : (3 + 4 * a) / t ^ 2 ≤ (3 + 4 * a) / (a ^ 2 / 4) :=
      div_le_div_of_nonneg_left (by positivity) ha4 ht2
    have hstep3 : (3 + 4 * a) / (a ^ 2 / 4) = 4 * (3 + 4 * a) / a ^ 2 := by
      field_simp [hapos.ne']
    linarith
  · exact convex_Icc _ _

private lemma local_zero_of_zero (I : Set ℝ) (hIopen : IsOpen I) (h0 : (0 : ℝ) ∉ I)
    (y : ℝ → ℝ) (hy : SolvesODE I y) (x0 : ℝ)
    (hx0 : x0 ∈ I) (hy0 : y x0 = 0) :
    y =ᶠ[𝓝 x0] fun _ : ℝ => 0 := by
  have hx0ne : x0 ≠ 0 := fun h => h0 (h ▸ hx0)
  obtain ⟨K, hvK⟩ := rhs_lipschitz_local x0 hx0ne
  have hv : ∀ᶠ t in 𝓝 x0,
      LipschitzOnWith K (fun u : ℝ => rhs t u) (Set.Icc (-1 : ℝ) 1) := by
    refine hvK.mono ?_
    intro t ht
    simpa using ht
  have htI : ∀ᶠ t in 𝓝 x0, t ∈ I := hIopen.mem_nhds hx0
  have hy_cont : ContinuousAt y x0 := (hy x0 hx0).continuousAt
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (y x0) := by
    rw [hy0]
    exact Ioo_mem_nhds (by norm_num) (by norm_num)
  have hy_pres : ∀ᶠ t in 𝓝 x0, y t ∈ Set.Ioo (-1 : ℝ) 1 :=
    hy_cont.tendsto.eventually hmem
  have hf : ∀ᶠ t in 𝓝 x0,
      HasDerivAt y (rhs t (y t)) t ∧ y t ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [htI, hy_pres] with t htI' hmem'
    exact ⟨hy t htI', Set.Ioo_subset_Icc_self hmem'⟩
  have hg : ∀ᶠ t in 𝓝 x0,
      HasDerivAt (fun _ : ℝ => (0 : ℝ)) (rhs t 0) t ∧
        (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    refine Eventually.of_forall fun t => ?_
    constructor
    · simpa [rhs] using hasDerivAt_const t (0 : ℝ)
    · simp
  have heq : y x0 = (fun _ : ℝ => (0 : ℝ)) x0 := hy0
  exact ODE_solution_unique_of_eventually (v := fun t u => rhs t u)
    (s := fun _ => Set.Icc (-1 : ℝ) 1) (t₀ := x0) (K := K)
    (f := y) (g := fun _ : ℝ => 0) hv hf hg heq

private noncomputable def W (y : ℝ → ℝ) (x : ℝ) : ℝ := 1 / (y x) ^ 2

private noncomputable def V (y : ℝ → ℝ) (x : ℝ) : ℝ := W y x / x ^ 4

private lemma hasDerivAt_W (I : Set ℝ) (y : ℝ → ℝ) (hy : SolvesODE I y) {x : ℝ}
    (hx : x ∈ I) (hxne : x ≠ 0) (hyne : y x ≠ 0) :
    HasDerivAt (W y) (4 / x * W y x - 2 / x ^ 2) x := by
  have h_y := hy x hx
  have hy2 := h_y.pow 2
  have hy2_fun : (fun t : ℝ => (y t) ^ 2) = y ^ 2 := by
    funext t
    simp [Pi.pow_apply]
  have hy2' : HasDerivAt (fun t : ℝ => (y t) ^ 2) (2 * y x * rhs x (y x)) x := by
    rw [← hy2_fun] at hy2
    convert hy2 using 1
    ring
  have hy2ne : y x ^ 2 ≠ 0 := pow_ne_zero 2 hyne
  have hW0 := hy2'.inv hy2ne
  have hW_fun : ((fun t : ℝ => (y t) ^ 2)⁻¹) = W y := by
    funext t
    unfold W
    rw [Pi.inv_apply, one_div]
  have hW_val : -(2 * y x * rhs x (y x)) / ((y x) ^ 2) ^ 2 =
      4 / x * W y x - 2 / x ^ 2 := by
    unfold W rhs
    field_simp [hxne, hyne]
    ring
  rw [hW_fun, hW_val] at hW0
  exact hW0

private lemma hasDerivAt_V (I : Set ℝ) (y : ℝ → ℝ) (hy : SolvesODE I y) {x : ℝ}
    (hx : x ∈ I) (hxne : x ≠ 0) (hyne : y x ≠ 0) :
    HasDerivAt (V y) (-2 / x ^ 6) x := by
  have hW := hasDerivAt_W I y hy hx hxne hyne
  have hpow := hasDerivAt_pow 4 x
  have hpow' : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
    convert hpow using 1
  have hV0 := hW.div hpow' (pow_ne_zero 4 hxne)
  have hV_fun : (W y / fun t : ℝ => t ^ 4) = V y := by
    funext t
    unfold V
    simp [Pi.div_apply]
  have hV_val : ((4 / x * W y x - 2 / x ^ 2) * x ^ 4 - W y x * (4 * x ^ 3)) /
      (x ^ 4) ^ 2 = -2 / x ^ 6 := by
    field_simp [hxne]
    ring
  rw [hV_fun, hV_val] at hV0
  exact hV0

private lemma hasDerivAt_g17 (x : ℝ) (hxne : x ≠ 0) :
    HasDerivAt (fun t : ℝ => 2 / (5 * t ^ 5)) (-2 / x ^ 6) x := by
  have hnum : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 x := hasDerivAt_const x (2 : ℝ)
  have hden : HasDerivAt (fun t : ℝ => 5 * t ^ 5) (25 * x ^ 4) x := by
    have h := (hasDerivAt_pow 5 x).const_mul (5 : ℝ)
    convert h using 1
    norm_num
    ring
  have hdenne : 5 * x ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hxne)
  have hdiv := hnum.div hden hdenne
  have hfun : ((fun _ : ℝ => (2 : ℝ)) / fun t : ℝ => 5 * t ^ 5) =
      fun t : ℝ => 2 / (5 * t ^ 5) := by
    funext t
    simp [Pi.div_apply]
  have hval : (0 * (5 * x ^ 5) - 2 * (25 * x ^ 4)) / (5 * x ^ 5) ^ 2 = -2 / x ^ 6 := by
    field_simp [hxne]
    ring
  rw [hfun, hval] at hdiv
  exact hdiv

private lemma classify_nonzero (I : Set ℝ) (hIopen : IsOpen I) (hIconn : IsPreconnected I)
    (hInon : I.Nonempty) (h0 : (0 : ℝ) ∉ I) (y : ℝ → ℝ) (hy : SolvesODE I y)
    (hne : ∀ x ∈ I, y x ≠ 0) :
    ∃ C : ℝ, PositiveRadicand I C ∧
      ((∀ x ∈ I, y x = fam C x) ∨
        (∀ x ∈ I, y x = -fam C x)) := by
  rcases hInon with ⟨x1, hx1⟩
  let F : ℝ → ℝ := fun x => V y x - 2 / (5 * x ^ 5)
  have hFderiv : ∀ x ∈ I, HasDerivAt F 0 x := by
    intro x hx
    have hxne : x ≠ 0 := fun h => h0 (h ▸ hx)
    have hyne := hne x hx
    have hV := hasDerivAt_V I y hy hx hxne hyne
    have hg := hasDerivAt_g17 x hxne
    have hsub := hV.sub hg
    have hfun : (V y - fun t : ℝ => 2 / (5 * t ^ 5)) = F := by
      funext t
      unfold F
      simp [Pi.sub_apply]
    rw [← hfun]
    convert hsub using 1
    ring
  let C : ℝ := F x1
  have hFdiff : DifferentiableOn ℝ F I := by
    intro x hx
    exact (hFderiv x hx).differentiableAt.differentiableWithinAt
  have hFderiv0 : Set.EqOn (deriv F) 0 I := by
    intro x hx
    exact (hFderiv x hx).deriv
  have hFconst : ∀ x ∈ I, F x = C := by
    intro x hx
    exact hIopen.is_const_of_deriv_eq_zero hIconn hFdiff hFderiv0 hx hx1
  have hW_eq : ∀ x ∈ I, W y x = 2 / (5 * x) + C * x ^ 4 := by
    intro x hx
    have hFx : F x = C := hFconst x hx
    have hxne : x ≠ 0 := fun h => h0 (h ▸ hx)
    unfold F V at hFx
    have hmul := congrArg (fun t : ℝ => t * x ^ 4) hFx
    field_simp [hxne] at hmul
    ring_nf at hmul
    field_simp [hxne]
    ring_nf
    linarith
  have hPosC : PositiveRadicand I C := by
    intro x hx
    rw [← hW_eq x hx]
    unfold W
    exact one_div_pos.mpr (sq_pos_of_ne_zero (hne x hx))
  have hsign : (∀ x ∈ I, 0 < y x) ∨ (∀ x ∈ I, y x < 0) := by
    let P : Set ℝ := {x : ℝ | x ∈ I ∧ 0 < y x}
    let N : Set ℝ := {x : ℝ | x ∈ I ∧ y x < 0}
    have hPopen : IsOpen P := by
      rw [isOpen_iff_mem_nhds]
      intro x0 hx0
      have hcont : ContinuousAt y x0 := (hy x0 hx0.1).continuousAt
      have hpos_ev : ∀ᶠ x in 𝓝 x0, 0 < y x :=
        hcont.tendsto.eventually (Ioi_mem_nhds hx0.2)
      filter_upwards [hIopen.mem_nhds hx0.1, hpos_ev] with x hxI hxpos
      exact ⟨hxI, hxpos⟩
    have hNopen : IsOpen N := by
      rw [isOpen_iff_mem_nhds]
      intro x0 hx0
      have hcont : ContinuousAt y x0 := (hy x0 hx0.1).continuousAt
      have hneg_ev : ∀ᶠ x in 𝓝 x0, y x < 0 :=
        hcont.tendsto.eventually (Iio_mem_nhds hx0.2)
      filter_upwards [hIopen.mem_nhds hx0.1, hneg_ev] with x hxI hxneg
      exact ⟨hxI, hxneg⟩
    have hdisj : Disjoint P N := by
      rw [Set.disjoint_left]
      intro x hxP hxN
      linarith [hxP.2, hxN.2]
    have hcover : I ⊆ P ∪ N := by
      intro x hx
      rcases lt_or_gt_of_ne (hne x hx) with hneg | hpos
      · exact Or.inr ⟨hx, hneg⟩
      · exact Or.inl ⟨hx, hpos⟩
    rcases lt_or_gt_of_ne (hne x1 hx1) with h1neg | h1pos
    · right
      have hNnon : (I ∩ N).Nonempty := ⟨x1, hx1, hx1, h1neg⟩
      have hsub := hIconn.subset_right_of_subset_union hPopen hNopen hdisj hcover hNnon
      intro x hx
      exact (hsub hx).2
    · left
      have hPnon : (I ∩ P).Nonempty := ⟨x1, hx1, hx1, h1pos⟩
      have hsub := hIconn.subset_left_of_subset_union hPopen hNopen hdisj hcover hPnon
      intro x hx
      exact (hsub hx).2
  refine ⟨C, hPosC, ?_⟩
  rcases hsign with hpos | hneg
  · left
    intro x hx
    have hypos := hpos x hx
    have hyne := hypos.ne'
    have hrad : 2 / (5 * x) + C * x ^ 4 = 1 / (y x) ^ 2 := by
      rw [← hW_eq x hx]
      unfold W
      rfl
    have hsqrt : Real.sqrt (2 / (5 * x) + C * x ^ 4) = 1 / y x := by
      rw [hrad]
      have hsq : (1 / y x) ^ 2 = 1 / (y x) ^ 2 := by
        field_simp [hyne]
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_pos (one_div_pos.mpr hypos)]
    unfold fam
    rw [hsqrt]
    field_simp [hyne]
  · right
    intro x hx
    have hyneg := hneg x hx
    have hyne := hyneg.ne
    have hrad : 2 / (5 * x) + C * x ^ 4 = 1 / (y x) ^ 2 := by
      rw [← hW_eq x hx]
      unfold W
      rfl
    have hsqrt : Real.sqrt (2 / (5 * x) + C * x ^ 4) = -1 / y x := by
      rw [hrad]
      have hsq : (-1 / y x) ^ 2 = 1 / (y x) ^ 2 := by
        field_simp [hyne]
      have hposneg : 0 < -1 / y x := by
        have hEq : -1 / y x = 1 / (-y x) := by
          field_simp [hyne]
        rw [hEq]
        exact one_div_pos.mpr (neg_pos.mpr hyneg)
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_pos hposneg]
    unfold fam
    rw [hsqrt]
    field_simp [hyne]

private lemma candidate_classification (I : Set ℝ) (hIopen : IsOpen I)
    (hIconn : IsPreconnected I) (hInon : I.Nonempty) (h0 : (0 : ℝ) ∉ I)
    (y : ℝ → ℝ) (hy : SolvesODE I y) :
    (∀ x ∈ I, y x = 0) ∨
      ∃ C : ℝ, PositiveRadicand I C ∧
        ((∀ x ∈ I, y x = fam C x) ∨
          (∀ x ∈ I, y x = -fam C x)) := by
  let S : Set ℝ := {x : ℝ | x ∈ I ∧ y x = 0}
  let T : Set ℝ := {x : ℝ | x ∈ I ∧ y x ≠ 0}
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x0 hx0
    have hloc := local_zero_of_zero I hIopen h0 y hy x0 hx0.1 hx0.2
    have hI_nhds : ∀ᶠ x in 𝓝 x0, x ∈ I := hIopen.mem_nhds hx0.1
    filter_upwards [hloc, hI_nhds] with x hxloc hxI
    exact ⟨hxI, hxloc⟩
  have hTopen : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro x0 hx0
    have hcont : ContinuousAt y x0 := (hy x0 hx0.1).continuousAt
    have hne_ev : ∀ᶠ x in 𝓝 x0, y x ≠ 0 := hcont.eventually_ne hx0.2
    have hI_nhds : ∀ᶠ x in 𝓝 x0, x ∈ I := hIopen.mem_nhds hx0.1
    filter_upwards [hne_ev, hI_nhds] with x hne hxI
    exact ⟨hxI, hne⟩
  by_cases hzero : ∃ x0 ∈ I, y x0 = 0
  · left
    rcases hzero with ⟨x0, hx0, hy0⟩
    have hdisj : Disjoint S T := by
      rw [Set.disjoint_left]
      intro x hxS hxT
      exact hxT.2 hxS.2
    have hcover : I ⊆ S ∪ T := by
      intro x hx
      by_cases hyx : y x = 0
      · exact Or.inl ⟨hx, hyx⟩
      · exact Or.inr ⟨hx, hyx⟩
    have hSnon : (I ∩ S).Nonempty := ⟨x0, hx0, hx0, hy0⟩
    have hsub := hIconn.subset_left_of_subset_union hSopen hTopen hdisj hcover hSnon
    intro x hx
    exact (hsub hx).2
  · right
    have hne : ∀ x ∈ I, y x ≠ 0 := by
      intro x hx hyx
      exact hzero ⟨x, hx, hyx⟩
    exact classify_nonzero I hIopen hIconn hInon h0 y hy hne

theorem p17 : p17_stmt := by
  intro I hIopen hIconn hInon h0
  refine ⟨?_, ?_, ?_⟩
  · exact zero_solves I
  · intro C hpos
    exact fam_solves I h0 C hpos
  · intro y hy
    exact candidate_classification I hIopen hIconn hInon h0 y hy

end

end awesome_exams.ma117.final.y2018_fall.p17

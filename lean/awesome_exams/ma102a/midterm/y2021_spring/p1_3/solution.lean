module

public import awesome_exams.ma102a.midterm.y2021_spring.p1_3.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p1_3

@[expose] public section

set_option linter.dupNamespace false in
theorem p1_3 : p1_3_stmt := by
  intro x y
  by_cases h0 : (x, y) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h0
    simp only [ite_true]
    constructor
    · rw [hasDerivAt_iff_tendsto_slope]
      have hlim : Filter.Tendsto (fun u : ℝ => |u| * Real.log |u|)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have h1 := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
        simp only [Real.rpow_one] at h1
        have h2 : Filter.Tendsto (fun u : ℝ => Real.log |u| * |u|)
            (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
          h1.comp tendsto_abs_nhdsNE_zero
        refine h2.congr' ?_
        filter_upwards with u
        exact mul_comm _ _
      have hlim2 : Filter.Tendsto (fun u : ℝ => 2 * (abs u * abs (Real.log (abs u))))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have h := Filter.Tendsto.const_mul 2 hlim.norm
        simpa [abs_mul] using h
      refine squeeze_zero_norm (fun u => ?_) hlim2
      by_cases hu0 : u = 0
      · subst hu0
        simp [slope]
      · have hval : f (u, (0 : ℝ)) = u ^ 2 * Real.log (u ^ 2) := by
          unfold f
          rw [ite_eq_right (by simpa using hu0)]
          simp
        have hf00 : f ((0 : ℝ), (0 : ℝ)) = 0 := by simp [f]
        rw [slope, hval, hf00]
        simp only [sub_zero, vsub_eq_sub, smul_eq_mul, Real.norm_eq_abs]
        have hlog : Real.log (u ^ 2) = 2 * Real.log (abs u) := by
          simp [Real.log_pow, Real.log_abs]
        rw [hlog]
        apply le_of_eq
        simp only [abs_mul, abs_pow, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        field_simp [abs_ne_zero.mpr hu0]
    · have hfun : (fun v : ℝ => f ((0 : ℝ), v)) = fun _ => (0 : ℝ) := by
        ext v
        by_cases hv : v = 0
        · subst hv
          simp [f]
        · have hp : ((0 : ℝ), v) ≠ (0, 0) := by simp [hv]
          simp [f, hp]
      rw [hfun]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have hxy : x ^ 2 + y ^ 2 > 0 := by
      have hsum : x ^ 2 + y ^ 2 ≠ 0 := by
        intro hz
        apply h0
        have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        simp [hx, hy]
      positivity
    simp only [h0, ite_false]
    have hmem : (x, y) ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) := by simpa using h0
    have hnh : ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ∈ nhds (x, y) :=
      isOpen_compl_singleton.mem_nhds hmem
    constructor
    · have hev : ∀ᶠ u : ℝ in nhds x, (u, y) ≠ (0, 0) :=
        ((continuous_id.prodMk continuous_const).tendsto x).eventually hnh
      have hlocal : (fun u : ℝ => f (u, y)) =ᶠ[nhds x]
          fun u : ℝ => u ^ 2 * Real.log (u ^ 2 + y ^ 2) := by
        filter_upwards [hev] with u hu
        simp [f, hu]
      have h1 := ((hasDerivAt_pow 2 x).mul
        (((hasDerivAt_pow 2 x).add_const (y ^ 2)).log (ne_of_gt hxy))).congr_of_eventuallyEq hlocal
      convert h1 using 1
      field_simp
      ring
    · have hev : ∀ᶠ v : ℝ in nhds y, (x, v) ≠ (0, 0) :=
        ((continuous_const.prodMk continuous_id).tendsto y).eventually hnh
      have hlocal : (fun v : ℝ => f (x, v)) =ᶠ[nhds y]
          fun v : ℝ => x ^ 2 * Real.log (x ^ 2 + v ^ 2) := by
        filter_upwards [hev] with v hv
        simp [f, hv]
      have h1 := (((hasDerivAt_pow 2 y).const_add (x ^ 2)).log (ne_of_gt hxy))
        |>.const_mul (x ^ 2) |>.congr_of_eventuallyEq hlocal
      convert h1 using 1
      ring

end

end awesome_exams.ma102a.midterm.y2021_spring.p1_3

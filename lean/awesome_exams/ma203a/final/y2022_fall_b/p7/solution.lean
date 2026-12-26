module

public import awesome_exams.ma203a.final.y2022_fall_b.p7.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma203a.final.y2022_fall_b.p7

@[expose] public section

private lemma abs_sub_le_of_deriv_bound {f : ℝ → ℝ} {a b M : ℝ}
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    (hbound : ∀ z ∈ Set.Icc a b, ‖deriv f z‖ ≤ M)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |f x - f y| ≤ M * |x - y| := by
  have key : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      |f u - f v| ≤ M * |u - v| := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hcont : ContinuousOn f (Set.Icc u v) := hdiff.continuousOn.mono hsub
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo u v) := by
      intro z hz
      have hza : a < z := lt_of_le_of_lt hu.1 hz.1
      have hzb : z < b := lt_of_lt_of_le hz.2 hv.2
      exact ((hdiff z ⟨hza.le, hzb.le⟩).differentiableAt
        (Filter.mem_of_superset (Ioo_mem_nhds hza hzb)
          Set.Ioo_subset_Icc_self)).differentiableWithinAt
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope f huv hcont hdiff'
    have hca : a < c := lt_of_le_of_lt hu.1 hc.1
    have hcb : c < b := lt_of_lt_of_le hc.2 hv.2
    have hcbound := hbound c ⟨hca.le, hcb.le⟩
    rw [hderiv] at hcbound
    have hyx : 0 < v - u := sub_pos.mpr huv
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hyx] at hcbound
    have hdiv : |f v - f u| ≤ M * (v - u) := (div_le_iff₀ hyx).mp hcbound
    calc |f u - f v| = |f v - f u| := abs_sub_comm _ _
      _ ≤ M * (v - u) := hdiv
      _ = M * |u - v| := by rw [abs_of_nonpos (sub_nonpos.mpr huv.le)]; ring
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact key x y hx hy hlt
  · simp
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y]
    exact key y x hy hx hgt

theorem p7 : p7_stmt := by
  intro F L a b hab hdiff ⟨M, hM0, hbound⟩ hconv
  have hsub_le : ∀ (n : ℕ) {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b →
      |F n x - F n y| ≤ M * |x - y| :=
    fun n {x y} hx hy => abs_sub_le_of_deriv_bound (hdiff n) (hbound n) hx hy
  have hLlip : ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b →
      |L x - L y| ≤ M * |x - y| := by
    intro x y hx hy
    apply le_of_tendsto' (((hconv x hx).sub (hconv y hy)).abs)
    exact fun n => hsub_le n hx hy
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases hab.eq_or_lt with hab_eq | hablt
  · subst b
    have h := (hconv a ⟨le_rfl, le_rfl⟩).eventually (Metric.ball_mem_nhds (L a) hε)
    filter_upwards [h] with n hn x hx
    have hxa : x = a := le_antisymm (Set.mem_Icc.mp hx).2 (Set.mem_Icc.mp hx).1
    subst x
    exact Metric.mem_ball'.mp hn
  obtain ⟨N, hN⟩ := exists_nat_gt (M * (b - a) / (ε / 4))
  have hNposR : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNpos : 0 < N := by exact_mod_cast hNposR
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNposR
  set step : ℝ := (b - a) / (N : ℝ) with hstep_def
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hablt) hNposR
  have hMstep : M * step < ε / 4 := by
    have h1 : M * (b - a) < (N : ℝ) * (ε / 4) :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 4)).mp hN
    rw [hstep_def, ← mul_div_assoc, div_lt_iff₀ hNposR]
    nlinarith
  set t : ℕ → ℝ := fun j => a + (j : ℝ) * step with ht_def
  have hNstep : (N : ℝ) * step = b - a := by
    rw [hstep_def, mul_div_cancel₀ _ hNne]
  have ht_mem : ∀ j : ℕ, j ≤ N → t j ∈ Set.Icc a b := by
    intro j hj
    have hjR : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    have hja : (0 : ℝ) ≤ (j : ℝ) * step := mul_nonneg (Nat.cast_nonneg j) hstep_pos.le
    have hjaN : (j : ℝ) * step ≤ b - a := by
      rw [← hNstep]
      exact mul_le_mul_of_nonneg_right hjR hstep_pos.le
    simp only [Set.mem_Icc, ht_def]
    constructor <;> linarith
  have hgrid : ∀ᶠ n in Filter.atTop, ∀ j ∈ Finset.range (N + 1),
      |L (t j) - F n (t j)| < ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hjN : j ≤ N := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj
    have := (hconv (t j) (ht_mem j hjN)).eventually
      (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 3))
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    rw [abs_sub_comm]
    exact hn
  filter_upwards [hgrid] with n hn x hx
  have hxa : (x - a) / step ≤ (N : ℝ) := by
    rw [div_le_iff₀ hstep_pos]
    linarith [(Set.mem_Icc.mp hx).2]
  set j : ℕ := ⌊(x - a) / step⌋₊ with hj_def
  have hjN : j ≤ N := Nat.floor_le_of_le hxa
  have hft_le : (j : ℝ) * step ≤ x - a := by
    have h := Nat.floor_le (show 0 ≤ (x - a) / step by
      apply div_nonneg (sub_nonneg.mpr hx.1) hstep_pos.le)
    rw [← hj_def] at h
    calc (j : ℝ) * step ≤ ((x - a) / step) * step := mul_le_mul_of_nonneg_right h hstep_pos.le
      _ = x - a := div_mul_cancel₀ _ (ne_of_gt hstep_pos)
  have hlt_fl : (x - a) / step < (j : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one ((x - a) / step)
    rwa [← hj_def] at h
  have hlt_step : x - a < ((j : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).mp hlt_fl
  have hdist : |x - t j| ≤ step := by
    have hxt : x - t j = (x - a) - (j : ℝ) * step := by
      simp only [ht_def]; ring
    rw [abs_le, hxt]
    constructor <;> linarith
  have hLj : t j ∈ Set.Icc a b := ht_mem j hjN
  have h1 : |L (t j) - F n (t j)| < ε / 3 := hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjN))
  have h2 : |F n x - F n (t j)| ≤ M * |x - t j| := hsub_le n hx hLj
  have h3 : |L (t j) - L x| ≤ M * |x - t j| := by
    have := hLlip hx hLj
    rwa [abs_sub_comm (L x) (L (t j))] at this
  have hMbound : M * |x - t j| ≤ M * step := mul_le_mul_of_nonneg_left hdist hM0
  rw [Real.dist_eq, abs_sub_comm (L x) (F n x)]
  have htri1 := abs_sub_le (F n x) (F n (t j)) (L x)
  have htri2 := abs_sub_le (F n (t j)) (L (t j)) (L x)
  rw [abs_sub_comm (F n (t j)) (L (t j))] at htri2
  linarith

end

end awesome_exams.ma203a.final.y2022_fall_b.p7

module

public import awesome_exams.ma127.midterm.y2018_spring_2.p1_2.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p1_2

open MeasureTheory Filter
open scoped Interval Topology

@[expose] public section

private noncomputable def g12 (x : ℝ) : ℝ :=
  1 / (x * (Real.log x) ^ 2)

private noncomputable def h12 (x : ℝ) : ℝ :=
  -(Real.log x)⁻¹

private lemma term12_eq_g12 (n : ℕ) : term12 n = g12 ((n : ℝ) + 2) := rfl

private lemma g12_antitoneOn : AntitoneOn g12 (Set.Ici (2 : ℝ)) := by
  intro x hx y hy hxy
  have hx2 : (2 : ℝ) ≤ x := hx
  have hy2 : (2 : ℝ) ≤ y := hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hpow_le : (Real.log x) ^ 2 ≤ (Real.log y) ^ 2 :=
    pow_le_pow_left₀ hlogx_nonneg hlog_le 2
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hprod_pos : 0 < x * (Real.log x) ^ 2 :=
    mul_pos hx0 (pow_pos hlogx_pos 2)
  have hprod_le : x * (Real.log x) ^ 2 ≤ y * (Real.log y) ^ 2 :=
    mul_le_mul hxy hpow_le (sq_nonneg _) (le_of_lt hy0)
  unfold g12
  exact one_div_le_one_div_of_le hprod_pos hprod_le

private lemma hasDerivAt_h12 {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt h12 (g12 x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have hinv : HasDerivAt (fun y : ℝ => (Real.log y)⁻¹)
      (-x⁻¹ / (Real.log x) ^ 2) x := hlog.inv hlog_pos.ne'
  have hneg := hinv.neg
  have hfun : h12 = fun y : ℝ => -(Real.log y)⁻¹ := rfl
  rw [hfun]
  convert hneg using 1
  unfold g12
  field_simp [hlog_pos.ne', hx0]

private lemma partial_sum_eq (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range N, term12 i =
      term12 0 + ∑ i ∈ Finset.Ico 2 (N + 1), g12 ((i : ℝ) + 1) := by
  have hNsplit : N = (N - 1) + 1 := by omega
  conv_lhs => rw [hNsplit, Finset.sum_range_succ']
  have hshift : ∑ i ∈ Finset.range (N - 1), term12 (i + 1) =
      ∑ k ∈ Finset.range (N - 1), g12 ((k : ℝ) + 3) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [term12_eq_g12]
    congr 1
    push_cast
    ring
  have hIco : ∑ i ∈ Finset.Ico 2 (N + 1), g12 ((i : ℝ) + 1) =
      ∑ k ∈ Finset.range (N - 1), g12 ((k : ℝ) + 3) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hlen : N + 1 - 2 = N - 1 := by omega
    rw [hlen]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    push_cast
    ring
  rw [hshift, ← hIco]
  exact add_comm _ _

private lemma term12_nonneg (n : ℕ) : 0 ≤ term12 n := by
  unfold term12
  have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hlog : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos hn2
  have hxpos : 0 < (n : ℝ) + 2 := by linarith
  positivity

private lemma partial_sum_le (N : ℕ) :
    ∑ i ∈ Finset.range N, term12 i ≤ term12 0 + 1 / Real.log 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Finset.range_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hterm : 0 ≤ term12 0 := term12_nonneg 0
    have hinv : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog2.le
    linarith
  · have hN1 : 1 ≤ N := hN
    rw [partial_sum_eq N hN1]
    have hanti : AntitoneOn g12 (Set.Icc ((2 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)) :=
      g12_antitoneOn.mono (fun x hx => hx.1)
    have hsum_le_int : ∑ i ∈ Finset.Ico 2 (N + 1), g12 ((i : ℝ) + 1) ≤
        ∫ x in (2 : ℝ)..((N + 1 : ℕ) : ℝ), g12 x := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (AntitoneOn.sum_le_integral_Ico (f := g12) (a := 2) (b := N + 1) (by omega) hanti)
    have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) ((N + 1 : ℕ) : ℝ),
        HasDerivAt h12 (g12 x) x := by
      intro x hx
      have hle : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ N + 1)
      rw [Set.uIcc_of_le hle] at hx
      exact hasDerivAt_h12 hx.1
    have hcont : ContinuousOn g12 (Set.Icc (2 : ℝ) ((N + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hlog_cont : ContinuousAt Real.log x := Real.continuousAt_log hx0.ne'
        have hprod_cont : ContinuousAt (fun y : ℝ => y * (Real.log y) ^ 2) x :=
          continuous_id.continuousAt.mul (hlog_cont.pow 2)
        exact hprod_cont.continuousWithinAt
      · intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
        exact (mul_pos hx0 (pow_pos hlog_pos 2)).ne'
    have hint : IntervalIntegrable g12 volume (2 : ℝ) ((N + 1 : ℕ) : ℝ) := by
      have hle : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ N + 1)
      have hcont_u : ContinuousOn g12 (Set.uIcc (2 : ℝ) ((N + 1 : ℕ) : ℝ)) := by
        rwa [Set.uIcc_of_le hle]
      exact hcont_u.intervalIntegrable
    have h_int_eq : (∫ x in (2 : ℝ)..((N + 1 : ℕ) : ℝ), g12 x) =
        h12 ((N + 1 : ℕ) : ℝ) - h12 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have h12N_nonpos : h12 ((N + 1 : ℕ) : ℝ) ≤ 0 := by
      unfold h12
      have hx1 : (1 : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 < N + 1)
      have hlogpos : 0 < Real.log ((N + 1 : ℕ) : ℝ) := Real.log_pos hx1
      exact neg_nonpos.mpr (inv_nonneg.mpr hlogpos.le)
    have h12two : h12 2 = -(1 / Real.log 2) := by
      unfold h12
      rw [one_div]
    have h_int_le : (∫ x in (2 : ℝ)..((N + 1 : ℕ) : ℝ), g12 x) ≤ 1 / Real.log 2 := by
      rw [h_int_eq, h12two]
      linarith [h12N_nonpos]
    linarith [hsum_le_int, h_int_le]

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt
  have hnonneg : ∀ n, 0 ≤ term12 n := term12_nonneg
  have hsumm : Summable term12 :=
    summable_of_sum_range_le hnonneg partial_sum_le
  have habs : absSeries12 := by
    unfold absSeries12
    exact hsumm.congr (fun n => (abs_of_nonneg (hnonneg n)).symm)
  have hseries : series12 := by
    unfold series12
    refine Summable.mono_filter (f := term12) (L₁ := SummationFilter.conditional ℕ)
      (L₂ := SummationFilter.unconditional ℕ) hsumm ?_
    simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)
  exact ⟨hseries, habs⟩

end

end awesome_exams.ma127.midterm.y2018_spring_2.p1_2

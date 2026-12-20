module

public import awesome_exams.ma117.final.y2018_fall.p2.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p2

open Filter MeasureTheory
open scoped Topology Interval

public section

private lemma integral_sqrt_zero_one :
    (∫ x in (0 : ℝ)..1, Real.sqrt x) = 2 / 3 := by
  have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) 1, Real.sqrt x = x ^ (1 / 2 : ℝ) := by
    intro x hx
    exact Real.sqrt_eq_rpow x
  rw [intervalIntegral.integral_congr hcongr]
  have h := integral_rpow (a := (0 : ℝ)) (b := 1) (r := (1 / 2 : ℝ)) (Or.inl (by norm_num))
  rw [h]
  norm_num

private lemma sum_reindex (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, Real.sqrt (2 * (k : ℝ) - 1)) =
      ∑ j ∈ Finset.range n, Real.sqrt (2 * (j : ℝ) + 1) := by
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k
    simp [Finset.mem_Icc, Finset.mem_Ico]
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  push_cast
  ring

private lemma normalized_sum_eq (n : ℕ) (hn : 1 ≤ n) :
    (1 / ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))) *
        (∑ k ∈ Finset.Icc 1 n, Real.sqrt (2 * (k : ℝ) - 1)) =
      (1 / (n : ℝ)) *
        (∑ j ∈ Finset.range n,
          Real.sqrt ((2 * (j : ℝ) + 1) / (2 * (n : ℝ)))) := by
  rw [sum_reindex n, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2npos : 0 < 2 * (n : ℝ) := by positivity
  have hposj : 0 ≤ 2 * (j : ℝ) + 1 := by positivity
  rw [Real.sqrt_div hposj]
  have hsqrtne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2npos).ne'
  field_simp [hnpos.ne', hsqrtne]

private lemma tendsto_midpoint_sum :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
      ∑ j ∈ Finset.range n,
        Real.sqrt ((2 * (j : ℝ) + 1) / (2 * (n : ℝ))))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, Real.sqrt x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hUC : UniformContinuousOn (fun x : ℝ => Real.sqrt x) (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_sqrt.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp hUC (ε / 2) hε2 with ⟨δ, hδpos, hδ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    have h1δ : 0 < 1 / δ := by positivity
    have hNcast : (1 / δ : ℝ) < (N : ℝ) := hN
    have hNr : (0 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hNr
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnne : (n : ℝ) ≠ 0 := hnpos.ne'
  have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hNlt : (1 : ℝ) / δ < (n : ℝ) := lt_of_lt_of_le hN hNle
  have h1_lt_nd : (1 : ℝ) < (n : ℝ) * δ := by
    have := (div_lt_iff₀ hδpos).mp hNlt
    simpa [mul_comm] using this
  have hinv_lt : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnpos]
    simpa [mul_comm] using h1_lt_nd
  let a : ℕ → ℝ := fun k => (k : ℝ) / (n : ℝ)
  let m : ℕ → ℝ := fun j => (2 * (j : ℝ) + 1) / (2 * (n : ℝ))
  have ha_step : ∀ j : ℕ, a (j + 1) - a j = 1 / (n : ℝ) := by
    intro j
    dsimp [a]
    push_cast
    field_simp [hnne]
    ring
  have ha0 : a 0 = 0 := by dsimp [a]; simp
  have han : a n = 1 := by dsimp [a]; field_simp [hnne]
  have hm_eq : ∀ j : ℕ, m j = (a j + a (j + 1)) / 2 := by
    intro j
    dsimp [m, a]
    push_cast
    field_simp [hnne]
    ring
  have hm_Icc : ∀ j : ℕ, j < n → m j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    dsimp [m]
    constructor
    · positivity
    · rw [div_le_one (by positivity : 0 < 2 * (n : ℝ))]
      have hjn : (j : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hj)
      linarith
  have hcont_f : Continuous fun x : ℝ => Real.sqrt x := Real.continuous_sqrt
  have hInt_split : (∫ x in (0 : ℝ)..1, Real.sqrt x) =
      ∑ j ∈ Finset.range n, ∫ x in a j..a (j + 1), Real.sqrt x := by
    have hint : ∀ k < n, IntervalIntegrable (fun x : ℝ => Real.sqrt x) volume (a k) (a (k+1)) :=
      fun k _ => hcont_f.intervalIntegrable _ _
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := fun x : ℝ => Real.sqrt x)
      (a := a) (n := n) hint
    rw [ha0, han] at hsum
    exact hsum.symm
  have hS_eq : (1 / (n : ℝ)) *
      (∑ j ∈ Finset.range n, Real.sqrt (m j)) =
      ∑ j ∈ Finset.range n, ∫ x in a j..a (j + 1), Real.sqrt (m j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const, smul_eq_mul, ha_step j]
  have hdiff : (∫ x in (0 : ℝ)..1, Real.sqrt x) -
        (1 / (n : ℝ)) * (∑ j ∈ Finset.range n, Real.sqrt (m j)) =
      ∑ j ∈ Finset.range n,
        ∫ x in a j..a (j + 1), (Real.sqrt x - Real.sqrt (m j)) := by
    rw [hInt_split, hS_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hab : a j ≤ a (j + 1) := by
      have hstep : a (j + 1) - a j = 1 / (n : ℝ) := ha_step j
      have hpos : 0 < 1 / (n : ℝ) := by positivity
      linarith
    have hsub : (∫ x in a j..a (j + 1), Real.sqrt x) -
        (∫ x in a j..a (j + 1), Real.sqrt (m j)) =
        ∫ x in a j..a (j + 1), (Real.sqrt x - Real.sqrt (m j)) := by
      have h := intervalIntegral.integral_sub
        (hcont_f.intervalIntegrable (a j) (a (j + 1)))
        (intervalIntegrable_const : IntervalIntegrable
          (fun _ : ℝ => Real.sqrt (m j)) volume (a j) (a (j + 1)))
      simpa [Pi.sub_apply] using h.symm
    exact hsub
  have hbound_j : ∀ j : ℕ, j < n →
      |∫ x in a j..a (j + 1), (Real.sqrt x - Real.sqrt (m j))| ≤
        (1 / (n : ℝ)) * (ε / 2) := by
    intro j hj
    have hab : a j ≤ a (j + 1) := by
      have hstep : a (j + 1) - a j = 1 / (n : ℝ) := ha_step j
      have hpos : 0 < 1 / (n : ℝ) := by positivity
      linarith
    have hcont_g : Continuous fun x : ℝ => Real.sqrt x - Real.sqrt (m j) :=
      hcont_f.sub continuous_const
    have hcont_abs : Continuous fun x : ℝ => |Real.sqrt x - Real.sqrt (m j)| :=
      hcont_g.abs
    have hpoint : ∀ x ∈ Set.Icc (a j) (a (j + 1)),
        |Real.sqrt x - Real.sqrt (m j)| ≤ ε / 2 := by
      intro x hx
      have hx0 : 0 ≤ x := by
        have haj0 : 0 ≤ a j := by dsimp [a]; positivity
        linarith [hx.1]
      have hx1 : x ≤ 1 := by
        have ha1 : a (j + 1) ≤ 1 := by
          have hjn : (j : ℝ) + 1 ≤ (n : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt hj)
          dsimp [a]
          push_cast
          rw [div_le_one hnpos]
          linarith
        linarith [hx.2]
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hmIcc : m j ∈ Set.Icc (0 : ℝ) 1 := hm_Icc j hj
      have hstep : a (j + 1) - a j = 1 / (n : ℝ) := ha_step j
      have hxmid : |x - m j| ≤ (a (j + 1) - a j) / 2 := by
        have hxm : m j = (a j + a (j + 1)) / 2 := hm_eq j
        have hlow : -(a (j + 1) - a j) / 2 ≤ x - m j := by linarith [hx.1, hxm]
        have hup : x - m j ≤ (a (j + 1) - a j) / 2 := by linarith [hx.2, hxm]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdist : dist x (m j) < δ := by
        rw [Real.dist_eq]
        have : (a (j + 1) - a j) / 2 = 1 / (2 * (n : ℝ)) := by
          rw [hstep]
          field_simp [hnne]
        have hlt : (a (j + 1) - a j) / 2 < δ := by
          rw [this]
          have : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
            rw [one_div_lt_one_div (by positivity) hnpos]
            linarith
          linarith
        exact lt_of_le_of_lt hxmid hlt
      have hucj := hδ x hxIcc (m j) hmIcc hdist
      rw [Real.dist_eq] at hucj
      exact le_of_lt hucj
    calc |∫ x in a j..a (j + 1), (Real.sqrt x - Real.sqrt (m j))|
        ≤ ∫ x in a j..a (j + 1), |Real.sqrt x - Real.sqrt (m j)| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a j..a (j + 1), (ε / 2) := by
          apply intervalIntegral.integral_mono_on hab
            (hcont_abs.intervalIntegrable _ _)
            (intervalIntegrable_const)
          intro x hx
          exact hpoint x hx
      _ = (1 / (n : ℝ)) * (ε / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, ha_step j]
  have hdiff_bound : |(∫ x in (0 : ℝ)..1, Real.sqrt x) -
      (1 / (n : ℝ)) * (∑ j ∈ Finset.range n, Real.sqrt (m j))| < ε := by
    rw [hdiff]
    calc |∑ j ∈ Finset.range n,
          ∫ x in a j..a (j + 1), (Real.sqrt x - Real.sqrt (m j))|
        ≤ ∑ j ∈ Finset.range n,
          |∫ x in a j..a (j + 1), (Real.sqrt x - Real.sqrt (m j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range n, ((1 / (n : ℝ)) * (ε / 2)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact hbound_j j (Finset.mem_range.mp hj)
      _ = (n : ℝ) * ((1 / (n : ℝ)) * (ε / 2)) := by simp
      _ = ε / 2 := by
          field_simp [hnne]
      _ < ε := by linarith
  rw [Real.dist_eq, abs_sub_comm]
  exact hdiff_bound

theorem p2 : p2_stmt := by
  constructor
  · refine Tendsto.congr' ?_ tendsto_midpoint_sum
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (normalized_sum_eq n hn).symm
  · exact integral_sqrt_zero_one

end

end awesome_exams.ma117.final.y2018_fall.p2

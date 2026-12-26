module
public import awesome_exams.ma127.midterm.y2025_spring.p7.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Lemma
set_option linter.style.header false
set_option linter.dupNamespace false
open Filter
open scoped Topology
namespace awesome_exams.ma127.midterm.y2025_spring.p7

@[expose] public section

private lemma conditional_summable_iff_tendsto (f : ℕ → ℝ) :
    Summable f (SummationFilter.conditional ℕ) ↔
      ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 L) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    unfold HasSum at hL
    rw [SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at hL
    exact hL
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    unfold HasSum
    rw [SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
    exact hL

private lemma conditional_tendsto_zero (f : ℕ → ℝ)
    (hf : Summable f (SummationFilter.conditional ℕ)) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := (conditional_summable_iff_tendsto f).mp hf
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 L) := by
    have := hL.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hdiff : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (n + 1), f i) - ∑ i ∈ Finset.range n, f i) atTop (𝓝 0) := by
    have := hshift.sub hL
    simpa using this
  have heq : (fun n : ℕ =>
      (∑ i ∈ Finset.range (n + 1), f i) - ∑ i ∈ Finset.range n, f i) = fun n => f n := by
    funext n
    rw [Finset.sum_range_succ]
    ring
  rwa [heq] at hdiff

private lemma abs_term7 (x : ℝ) (n : ℕ) :
    |term7 x n| = |2 * x| ^ (n + 1) / Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
  unfold term7
  have hden : (0 : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
    apply Real.sqrt_pos.mpr
    positivity
  have hnum : |(-1 : ℝ) ^ n * (2 * x) ^ (n + 1)| = |2 * x| ^ (n + 1) := by
    rw [abs_mul, abs_pow, abs_pow]
    have : |(-1 : ℝ)| = 1 := by norm_num
    rw [this]
    norm_num
  rw [abs_div, hnum, abs_of_pos hden]

private lemma term7_half (n : ℕ) :
    term7 (1 / 2) n = (-1 : ℝ) ^ n / Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
  unfold term7
  have h : (2 * (1 / 2 : ℝ)) ^ (n + 1) = 1 := by norm_num
  rw [h, mul_one]

private lemma term7_neg_half (n : ℕ) :
    term7 (-(1 / 2)) n = -1 / Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
  unfold term7
  have h : (2 * (-(1 / 2) : ℝ)) = (-1 : ℝ) := by norm_num
  rw [h]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
    rw [← pow_add]
    have : n + (n + 1) = 2 * n + 1 := by omega
    rw [this]
    rw [pow_add, pow_mul]
    norm_num
  rw [hsign]

private lemma helper_antitone :
    Antitone (fun n : ℕ => (1 : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1)) := by
  intro m n hmn
  have hmle : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hmnn : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hle : (m : ℝ) ^ 2 + (m : ℝ) + 1 ≤ (n : ℝ) ^ 2 + (n : ℝ) + 1 := by nlinarith
  have hsqrt : Real.sqrt ((m : ℝ) ^ 2 + (m : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) :=
    Real.sqrt_le_sqrt hle
  have hs1 : (0 : ℝ) < Real.sqrt ((m : ℝ) ^ 2 + (m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : (0 : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [one_div_le_one_div hs2 hs1]
  exact hsqrt

private lemma helper_tendsto_zero :
    Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) ≤ 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith
    exact one_div_le_one_div_of_le hnpos hsq
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) hbound ?_
  simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma summable_conditional_half :
    Summable (fun n : ℕ => term7 (1 / 2) n) (SummationFilter.conditional ℕ) := by
  obtain ⟨l, hl⟩ :=
    helper_antitone.tendsto_alternating_series_of_tendsto_zero helper_tendsto_zero
  rw [conditional_summable_iff_tendsto]
  refine ⟨l, ?_⟩
  refine Filter.Tendsto.congr' ?_ hl
  refine Filter.Eventually.of_forall fun n => ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [term7_half i]
  simp [div_eq_mul_inv]

private lemma not_summable_abs_half :
    ¬ Summable (fun n : ℕ => |term7 (1 / 2) n|) := by
  intro hsum
  have hg : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hsum
    intro n
    rw [abs_term7]
    have hden : Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hnum : |2 * (1 / 2 : ℝ)| ^ (n + 1) = 1 := by norm_num
    rw [hnum]
    exact one_div_le_one_div_of_le (by positivity) hden
  have hsum1' : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    refine hg.congr ?_
    intro n
    push_cast
    ring
  have hsum0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 1).mp hsum1'
  exact Real.not_summable_one_div_natCast hsum0

private lemma not_summable_conditional_neg_half :
    ¬ Summable (fun n : ℕ => term7 (-(1 / 2)) n) (SummationFilter.conditional ℕ) := by
  intro hsum
  obtain ⟨L, hL⟩ := (conditional_summable_iff_tendsto _).mp hsum
  have hpart_eq : (fun n : ℕ => ∑ i ∈ Finset.range n, term7 (-(1 / 2)) i) =
      fun n : ℕ => -∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) ^ 2 + (i : ℝ) + 1) := by
    funext n
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [term7_neg_half i]
    ring
  rw [hpart_eq] at hL
  have hS_ge : ∀ n : ℕ,
      (∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) ≤
        ∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) ^ 2 + (i : ℝ) + 1) := by
    intro n
    apply Finset.sum_le_sum
    intro i _
    have hden : Real.sqrt ((i : ℝ) ^ 2 + (i : ℝ) + 1) ≤ (i : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
    exact one_div_le_one_div_of_le (by positivity) hden
  have hS_top : Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) ^ 2 + (i : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_mono hS_ge Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hneg_bot : Tendsto (fun n : ℕ =>
      -∑ i ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((i : ℝ) ^ 2 + (i : ℝ) + 1)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hS_top
  exact (not_tendsto_nhds_of_tendsto_atBot hneg_bot L) hL


private lemma summable_abs_of_abs_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    Summable (fun n : ℕ => |term7 x n|) := by
  have hr : |2 * x| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hgeo0 : Summable (fun n : ℕ => |2 * x| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg (2 * x)) hr
  have hgeo : Summable (fun n : ℕ => |2 * x| ^ (n + 1)) := by
    have := hgeo0.mul_left |2 * x|
    refine this.congr ?_
    intro n
    rw [pow_succ]
    ring
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) ?_ hgeo
  intro n
  rw [abs_term7]
  have hden1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
    rw [Real.one_le_sqrt]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hnum_nonneg : (0 : ℝ) ≤ |2 * x| ^ (n + 1) := by positivity
  exact div_le_self hnum_nonneg hden1

private lemma not_summable_conditional_of_abs_gt_half {x : ℝ} (hx : (1 / 2 : ℝ) < |x|) :
    ¬ Summable (fun n : ℕ => term7 x n) (SummationFilter.conditional ℕ) := by
  intro hsum
  have hterm0 := conditional_tendsto_zero _ hsum
  have habs0 : Tendsto (fun n : ℕ => |term7 x n|) atTop (𝓝 0) := by
    have := hterm0.norm
    simpa [Real.norm_eq_abs] using this
  have hlt1 : ∀ᶠ n : ℕ in atTop, |term7 x n| < 1 := by
    have := (Metric.tendsto_nhds.mp habs0) 1 one_pos
    simpa [Real.dist_eq] using this
  have hr : 1 < |2 * x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  let r := |2 * x|
  have hrpos : 0 < r := by linarith
  let b := Real.log r / 2
  have hb : 0 < b := by
    have : 0 < Real.log r := Real.log_pos hr
    positivity
  let c := Real.exp b
  have hc1 : 1 < c := Real.one_lt_exp_iff.mpr hb
  have hc2 : c ^ 2 = r := by
    dsimp [c]
    rw [sq, ← Real.exp_add]
    have hsum : b + b = Real.log r := by dsimp [b]; ring
    rw [hsum, Real.exp_log hrpos]
  have hcomp : (fun n : ℕ => (n : ℝ)) =o[atTop] fun n : ℕ => c ^ n := by
    have hlit := (isLittleO_pow_exp_pos_mul_atTop (k := 1) hb).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hg : (fun n : ℕ => Real.exp (b * (n : ℝ))) = fun n : ℕ => c ^ n := by
      funext n
      rw [mul_comm, Real.exp_nat_mul]
    simpa [Function.comp_def, pow_one, hg] using hlit
  have hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ (1 / 2) * c ^ n := by
    have h := (Asymptotics.isLittleO_iff.mp hcomp) (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [h] with n hn
    have hcpos : (0 : ℝ) < c := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)),
      abs_of_pos (pow_pos hcpos n)] at hn
    simpa using hn
  have hev_n : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ c ^ n := by
    filter_upwards [hbound, eventually_ge_atTop 1] with n hn hn1
    have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hcpow_nonneg : (0 : ℝ) ≤ c ^ n := pow_nonneg (by linarith) n
    nlinarith
  have hlow : ∀ᶠ n : ℕ in atTop, 1 ≤ |term7 x n| := by
    filter_upwards [hev_n, eventually_ge_atTop 1] with n hcn _hn1
    rw [abs_term7]
    have hsqrt_le : Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hstep1 : |2 * x| ^ (n + 1) / ((n : ℝ) + 1) ≤
        |2 * x| ^ (n + 1) / Real.sqrt ((n : ℝ) ^ 2 + (n : ℝ) + 1) := by
      gcongr
    have hstep2 : 1 ≤ |2 * x| ^ (n + 1) / ((n : ℝ) + 1) := by
      have hc_pos : 0 < c := by linarith
      have hr_eq : |2 * x| = c ^ 2 := hc2.symm
      have hpow : |2 * x| ^ (n + 1) = c ^ (2 * (n + 1)) := by
        rw [hr_eq, ← pow_mul]
      rw [hpow]
      have hquot : c ^ (2 * (n + 1)) / c ^ n = c ^ (n + 2) := by
        rw [div_eq_mul_inv, ← pow_sub₀ c hc_pos.ne' (by omega : n ≤ 2 * (n + 1))]
        congr 1
        omega
      have hdiv : c ^ (2 * (n + 1)) / c ^ n ≤ c ^ (2 * (n + 1)) / ((n : ℝ) + 1) := by
        gcongr
      have hone : (1 : ℝ) ≤ c ^ (n + 2) := one_le_pow₀ hc1.le
      calc (1 : ℝ) ≤ c ^ (n + 2) := hone
        _ = c ^ (2 * (n + 1)) / c ^ n := hquot.symm
        _ ≤ c ^ (2 * (n + 1)) / ((n : ℝ) + 1) := hdiv
    linarith
  rw [eventually_atTop] at hlow hlt1
  obtain ⟨N1, hN1⟩ := hlow
  obtain ⟨N2, hN2⟩ := hlt1
  have h := hN2 (max N1 N2) (le_max_right _ _)
  have h2 := hN1 (max N1 N2) (le_max_left _ _)
  linarith



theorem p7_1 : p7_1_stmt := by
  intro x
  constructor
  · intro hcond
    by_contra hnot
    rcases (not_and_or.mp hnot) with hleft | hright
    · have hle : x ≤ -(1 / 2 : ℝ) := le_of_not_gt hleft
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hxabs : (1 / 2 : ℝ) < |x| := by
          rw [abs_of_neg (by linarith : x < 0)]
          linarith
        exact not_summable_conditional_of_abs_gt_half hxabs hcond
      · rw [heq] at hcond
        exact not_summable_conditional_neg_half hcond
    · have hgt : (1 / 2 : ℝ) < x := lt_of_not_ge hright
      have hxabs : (1 / 2 : ℝ) < |x| := by
        rw [abs_of_pos (by linarith : 0 < x)]
        exact hgt
      exact not_summable_conditional_of_abs_gt_half hxabs hcond
  · rintro ⟨hgt, hle⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hxabs : |x| < (1 / 2 : ℝ) := by
        rw [abs_lt]
        exact ⟨hgt, hlt⟩
      have hA := summable_abs_of_abs_lt_half hxabs
      have hsum_uncond : Summable (fun n : ℕ => term7 x n) := Summable.of_abs hA
      exact Summable.mono_filter hsum_uncond (by
        simp only [SummationFilter.unconditional]
        exact SummationFilter.le_atTop)
    · rw [heq]
      exact summable_conditional_half

theorem p7_2 : p7_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact summable_abs_of_abs_lt_half hx
  · exact summable_conditional_half
  · exact not_summable_abs_half
  · exact not_summable_conditional_neg_half

end

end awesome_exams.ma127.midterm.y2025_spring.p7

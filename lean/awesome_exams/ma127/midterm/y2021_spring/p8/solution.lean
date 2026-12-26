module

public import awesome_exams.ma127.midterm.y2021_spring.p8.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.Defs -- shake: keep
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p8

@[expose] public section

open Filter MeasureTheory
open scoped Topology

private lemma summable_conditional_iff (f : ℕ → ℝ) :
    Summable f (SummationFilter.conditional ℕ) ↔
      ∃ a, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 a) := by
  rw [Summable]
  simp only [HasSum, SummationFilter.conditional_filter_eq_map_range]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Filter.tendsto_map'_iff] at ha
    simpa [Function.comp_def] using ha
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Filter.tendsto_map'_iff]
    simpa [Function.comp_def] using ha

private lemma log_add_two_pos (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) := by
  apply Real.log_pos
  have : (2 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.le_add_left 2 n
  linarith

private lemma abs_term8 (p : ℝ) (n : ℕ) :
    |term8 p n| = 1 / (((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2) := by
  unfold term8
  have hbase : 0 < (n : ℝ) + 2 := by positivity
  have hlog : 0 < Real.log ((n : ℝ) + 2) := log_add_two_pos n
  have hden : 0 < ((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos hbase p) (pow_pos hlog 2)
  rw [abs_div, abs_of_pos hden, abs_pow]
  have hneg : |(-1 : ℝ)| = 1 := by norm_num
  rw [hneg, one_pow]

private lemma term8_u_antitone {p : ℝ} (hp : 0 < p) :
    Antitone (fun n : ℕ => 1 / (((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2)) := by
  apply antitone_nat_of_succ_le
  intro n
  push_cast
  have hm0 : 0 < (n : ℝ) + 2 := by positivity
  have hm1 : 0 < (n : ℝ) + 1 + 2 := by positivity
  have hlogm : 0 < Real.log ((n : ℝ) + 2) := log_add_two_pos n
  have hbase_le : (n : ℝ) + 2 ≤ (n : ℝ) + 1 + 2 := by linarith
  have hpow_le : ((n : ℝ) + 2) ^ p ≤ ((n : ℝ) + 1 + 2) ^ p :=
    Real.rpow_le_rpow hm0.le hbase_le hp.le
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 1 + 2) :=
    Real.log_le_log hm0 hbase_le
  have hlog_sq_le : (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (Real.log ((n : ℝ) + 1 + 2)) ^ 2 :=
    pow_le_pow_left₀ hlogm.le hlog_le 2
  have hprod_le : ((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2 ≤
      ((n : ℝ) + 1 + 2) ^ p * (Real.log ((n : ℝ) + 1 + 2)) ^ 2 := by
    exact mul_le_mul hpow_le hlog_sq_le (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hm1 p))
  have hsmall_pos : 0 < ((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos hm0 p) (pow_pos hlogm 2)
  exact one_div_le_one_div_of_le hsmall_pos hprod_le

private noncomputable def g8 (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2)

private lemma g8_antitone : Antitone g8 := by
  have h := term8_u_antitone (p := (1 : ℝ)) (by norm_num)
  have hfun : (fun n : ℕ =>
      1 / (((n : ℝ) + 2) ^ (1 : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2)) = g8 := by
    funext n
    simp [g8, Real.rpow_one]
  rwa [hfun] at h

private lemma g8_nonneg (n : ℕ) : 0 ≤ g8 n := by
  have h : 0 < ((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2 :=
    mul_pos (by positivity) (pow_pos (log_add_two_pos n) 2)
  exact div_nonneg zero_le_one h.le

private lemma g8_summable : Summable g8 := by
  have hmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → g8 n ≤ g8 m := by
    intro m n _ hmn
    exact g8_antitone hmn
  have hcond : Summable (fun k : ℕ => (2 : ℝ) ^ k * g8 (2 ^ k)) := by
    let C : ℝ := 1 / (Real.log 2) ^ 2
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hCsum : Summable (fun k : ℕ => C / (k : ℝ) ^ 2) := by
      have h := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : 1 < 2)).mul_left C
      have hfun : (fun k : ℕ => C * (1 / (k : ℝ) ^ 2)) = fun k : ℕ => C / (k : ℝ) ^ 2 := by
        funext k
        rw [mul_one_div]
      rwa [hfun] at h
    have hbound : ∀ᶠ k : ℕ in atTop, ‖(2 : ℝ) ^ k * g8 (2 ^ k)‖ ≤ C / (k : ℝ) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      let X : ℝ := ((2 ^ k : ℕ) : ℝ)
      have hXpos : 0 < X := by
        dsimp [X]; positivity
      have hXge1 : 1 ≤ X := by
        dsimp [X]
        have : (1 : ℕ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        exact_mod_cast this
      have hXle : X ≤ X + 2 := by linarith
      have hXcast : (2 : ℝ) ^ k = X := by
        dsimp [X]; push_cast; ring
      have hlogX : Real.log X = (k : ℝ) * Real.log 2 := by
        dsimp [X]; push_cast; rw [Real.log_pow]
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlog_le : Real.log X ≤ Real.log (X + 2) := by
        apply Real.log_le_log hXpos
        linarith
      have hklog_pos : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (by linarith) hlog2pos.le
      have hlog_sq_le : ((k : ℝ) * Real.log 2) ^ 2 ≤ (Real.log (X + 2)) ^ 2 := by
        have hle : (k : ℝ) * Real.log 2 ≤ Real.log (X + 2) := by linarith
        exact pow_le_pow_left₀ hklog_pos hle 2
      have hDsmall_pos : 0 < X * ((k : ℝ) * Real.log 2) ^ 2 :=
        mul_pos hXpos (by positivity)
      have hDle : X * ((k : ℝ) * Real.log 2) ^ 2 ≤ (X + 2) * (Real.log (X + 2)) ^ 2 := by
        exact mul_le_mul hXle hlog_sq_le (sq_nonneg _) (by linarith)
      have hXdiv_le : X / ((X + 2) * (Real.log (X + 2)) ^ 2) ≤
          X / (X * ((k : ℝ) * Real.log 2) ^ 2) := by
        exact div_le_div_of_nonneg_left (le_of_lt hXpos) hDsmall_pos hDle
      have hXdiv_eq : X / (X * ((k : ℝ) * Real.log 2) ^ 2) =
          1 / ((k : ℝ) * Real.log 2) ^ 2 := by
        field_simp [hXpos.ne']
      have hCe : 1 / ((k : ℝ) * Real.log 2) ^ 2 = C / (k : ℝ) ^ 2 := by
        dsimp [C]
        field_simp [hlog2pos.ne', (by linarith : (k : ℝ) ≠ 0)]
      have hpt : (2 : ℝ) ^ k * g8 (2 ^ k) = X / ((X + 2) * (Real.log (X + 2)) ^ 2) := by
        simp only [g8, X]
        push_cast
        ring
      have hnonneg : 0 ≤ (2 : ℝ) ^ k * g8 (2 ^ k) := by
        rw [hpt]
        exact div_nonneg (le_of_lt hXpos) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hpt]
      calc X / ((X + 2) * (Real.log (X + 2)) ^ 2)
          ≤ X / (X * ((k : ℝ) * Real.log 2) ^ 2) := hXdiv_le
        _ = 1 / ((k : ℝ) * Real.log 2) ^ 2 := hXdiv_eq
        _ = C / (k : ℝ) ^ 2 := hCe
    exact Summable.of_norm_bounded_eventually_nat hCsum hbound
  exact (summable_condensed_iff_of_nonneg g8_nonneg hmono).mp hcond

private lemma term8_abs_le_g8 {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    |term8 p n| ≤ g8 n := by
  rw [abs_term8]
  have hbase : 0 < (n : ℝ) + 2 := by positivity
  have hlog : 0 < Real.log ((n : ℝ) + 2) := log_add_two_pos n
  have hbase1 : 1 ≤ (n : ℝ) + 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.le_add_left 2 n
    linarith
  have hpow : ((n : ℝ) + 2) ^ (1 : ℝ) ≤ ((n : ℝ) + 2) ^ p :=
    Real.rpow_le_rpow_of_exponent_le hbase1 hp
  rw [Real.rpow_one] at hpow
  have hsmall_pos : 0 < ((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2 :=
    mul_pos hbase (pow_pos hlog 2)
  have hden_le : ((n : ℝ) + 2) * (Real.log ((n : ℝ) + 2)) ^ 2 ≤
      ((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2 :=
    mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  simpa [g8] using one_div_le_one_div_of_le hsmall_pos hden_le

theorem p8 : p8_stmt := by
  constructor
  · intro p hp
    have hfp : Summable (fun n : ℕ =>
        1 / (((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) g8_summable
      · have hlog : 0 < Real.log ((n : ℝ) + 2) := log_add_two_pos n
        have h : 0 < ((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2 :=
          mul_pos (Real.rpow_pos_of_pos (by positivity) p) (pow_pos hlog 2)
        exact div_nonneg zero_le_one h.le
      · have := term8_abs_le_g8 hp n
        rwa [abs_term8] at this
    refine hfp.congr (fun n => ?_)
    exact (abs_term8 p n).symm
  · intro p hp0 hp1
    constructor
    · have hanti : Antitone (fun n : ℕ =>
          1 / (((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2)) :=
        term8_u_antitone hp0
      have hbase_tend : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ p) atTop atTop := by
        have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
          Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
        exact (tendsto_rpow_atTop hp0).comp hden
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hCterm : Tendsto (fun n : ℕ =>
          (1 / (Real.log 2) ^ 2) / (((n : ℝ) + 2) ^ p)) atTop (𝓝 0) :=
        Filter.Tendsto.const_div_atTop hbase_tend (1 / (Real.log 2) ^ 2)
      have ht0 : Tendsto (fun n : ℕ =>
          1 / (((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => ?_) (fun n => ?_) hCterm
        · have hlog : 0 < Real.log ((n : ℝ) + 2) := log_add_two_pos n
          have h : 0 < ((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2 :=
            mul_pos (Real.rpow_pos_of_pos (by positivity) p) (pow_pos hlog 2)
          exact div_nonneg zero_le_one h.le
        · have hbase : 0 < (n : ℝ) + 2 := by positivity
          have hXpos : 0 < ((n : ℝ) + 2) ^ p := Real.rpow_pos_of_pos hbase p
          have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) + 2) := by
            apply Real.log_le_log (by norm_num)
            have : (2 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.le_add_left 2 n
            exact this
          have hlog_sq : (Real.log 2) ^ 2 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 :=
            pow_le_pow_left₀ hlog2pos.le hlog_ge 2
          have hprod : ((n : ℝ) + 2) ^ p * (Real.log 2) ^ 2 ≤
              ((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_sq hXpos.le
          have hsmall_pos : 0 < ((n : ℝ) + 2) ^ p * (Real.log 2) ^ 2 :=
            mul_pos hXpos (pow_pos hlog2pos 2)
          have hle := one_div_le_one_div_of_le hsmall_pos hprod
          have heq : 1 / (((n : ℝ) + 2) ^ p * (Real.log 2) ^ 2) =
              (1 / (Real.log 2) ^ 2) / ((n : ℝ) + 2) ^ p := by
            field_simp [hXpos.ne', hlog2pos.ne']
          rwa [heq] at hle
      obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero ht0
      let u : ℕ → ℝ := fun n =>
        1 / (((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2)
      have hterm_neg : ∀ n : ℕ, term8 p n = - ((-1 : ℝ) ^ n * u n) := by
        intro n
        unfold term8
        dsimp [u]
        have hpow : (-1 : ℝ) ^ (n + 3) = - ((-1 : ℝ) ^ n) := by
          rw [pow_add]
          norm_num
        rw [hpow, div_eq_mul_inv, one_div]
        ring
      have hsum_eq : ∀ M : ℕ, (∑ n ∈ Finset.range M, term8 p n) =
          - (∑ n ∈ Finset.range M, (-1 : ℝ) ^ n * u n) := by
        intro M
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun n _ => hterm_neg n)
      have hS : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, term8 p n)
          atTop (𝓝 (-l)) := by
        refine hl.neg.congr' ?_
        filter_upwards with M
        exact (hsum_eq M).symm
      exact (summable_conditional_iff _).mpr ⟨-l, hS⟩
    · intro hsum_abs
      let q : ℝ := (p + 1) / 2
      have hpq : p < q := by dsimp [q]; linarith
      have hq1 : q < 1 := by dsimp [q]; linarith
      let δ : ℝ := q - p
      have hδpos : 0 < δ := by dsimp [δ]; linarith
      let r : ℝ := δ / 2
      have hrpos : 0 < r := by dsimp [r]; linarith
      have hlittle := isLittleO_log_rpow_atTop (r := r) hrpos
      have hevR : ∀ᶠ x : ℝ in atTop, |Real.log x| ≤ x ^ r := by
        filter_upwards [hlittle.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with x hx hx1
        have hxpos : 0 < x := by linarith
        simpa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hxpos r)] using hx
      have hden_tend : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
      have hevn : ∀ᶠ n : ℕ in atTop, |Real.log ((n : ℝ) + 2)| ≤ ((n : ℝ) + 2) ^ r :=
        hden_tend.eventually hevR
      have hevsq : ∀ᶠ n : ℕ in atTop, (Real.log ((n : ℝ) + 2)) ^ 2 ≤ ((n : ℝ) + 2) ^ δ := by
        filter_upwards [hevn] with n hn
        have hbase : 0 < (n : ℝ) + 2 := by positivity
        have hsq : (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (((n : ℝ) + 2) ^ r) ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg (Real.log ((n : ℝ) + 2))) hn 2
          simpa [sq_abs] using h
        have hpow2 : (((n : ℝ) + 2) ^ r) ^ 2 = ((n : ℝ) + 2) ^ δ := by
          have h1 : (((n : ℝ) + 2) ^ r) ^ 2 = (((n : ℝ) + 2) ^ r) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [h1, ← Real.rpow_mul hbase.le r (2 : ℝ)]
          congr 1
          dsimp [r, δ]
          ring
        rwa [hpow2] at hsq
      have hev_lower : ∀ᶠ n : ℕ in atTop,
          (1 : ℝ) / (((n : ℝ) + 2) ^ q) ≤ |term8 p n| := by
        filter_upwards [hevsq] with n hn
        have hbase : 0 < (n : ℝ) + 2 := by positivity
        have hXp : 0 < ((n : ℝ) + 2) ^ p := Real.rpow_pos_of_pos hbase p
        have hlog : 0 < Real.log ((n : ℝ) + 2) := log_add_two_pos n
        have hden_le : ((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2 ≤
            ((n : ℝ) + 2) ^ q := by
          calc ((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2
              ≤ ((n : ℝ) + 2) ^ p * ((n : ℝ) + 2) ^ δ :=
                mul_le_mul_of_nonneg_left hn hXp.le
            _ = ((n : ℝ) + 2) ^ (p + δ) := (Real.rpow_add hbase p δ).symm
            _ = ((n : ℝ) + 2) ^ q := by
                congr 1
                dsimp [δ]
                ring
        have hsmall_pos : 0 < ((n : ℝ) + 2) ^ p * (Real.log ((n : ℝ) + 2)) ^ 2 :=
          mul_pos hXp (pow_pos hlog 2)
        rw [abs_term8]
        exact one_div_le_one_div_of_le hsmall_pos hden_le
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_lower
      have hshift : Summable (fun n : ℕ => |term8 p (n + N)|) :=
        (summable_nat_add_iff N).mpr hsum_abs
      have hcomp : Summable (fun n : ℕ => (1 : ℝ) / ((((n + N : ℕ) : ℝ) + 2) ^ q)) := by
        refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hshift
        · have h : 0 < (((n + N : ℕ) : ℝ) + 2) ^ q :=
            Real.rpow_pos_of_pos (by positivity) q
          exact div_nonneg zero_le_one h.le
        · have h := hN (n + N) (Nat.le_add_left N n)
          simpa using h
      have hcomp2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + (N + 2) : ℕ) : ℝ) ^ q) := by
        refine hcomp.congr (fun n => ?_)
        have harg : ((n + N : ℕ) : ℝ) + 2 = ((n + (N + 2) : ℕ) : ℝ) := by
          push_cast
          ring
        rw [harg]
      have hqsumm : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ q) :=
        (summable_nat_add_iff (N + 2) (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ q)).mp hcomp2
      have hqgt : 1 < q := (Real.summable_one_div_nat_rpow (p := q)).mp hqsumm
      linarith

end

end awesome_exams.ma127.midterm.y2021_spring.p8

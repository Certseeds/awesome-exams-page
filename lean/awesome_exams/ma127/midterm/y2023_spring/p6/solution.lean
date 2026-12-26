module

public import awesome_exams.ma127.midterm.y2023_spring.p6.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p6

open Filter
open scoped Topology

@[expose] public section

theorem p6_1 : p6_1_stmt := by
  intro a b hb hba ha1
  have ha0 : 0 < a := lt_trans hb hba
  have hgeo : Summable (fun n : ℕ => a ^ (n + 1)) := by
    have h : Summable (fun n : ℕ => a ^ n) :=
      summable_geometric_of_abs_lt_one (by rw [abs_of_pos ha0]; exact ha1)
    exact (summable_nat_add_iff 1).mpr h
  refine Summable.of_nonneg_of_le ?_ ?_ hgeo
  · intro n
    unfold term61
    split_ifs with h
    · exact div_nonneg (pow_nonneg (le_of_lt ha0) _) (Real.sqrt_nonneg _)
    · exact div_nonneg (pow_nonneg (le_of_lt hb) _) (Real.sqrt_nonneg _)
  · intro n
    unfold term61
    have hpow : 0 ≤ a ^ (n + 1) := pow_nonneg (le_of_lt ha0) _
    have hbpow : 0 ≤ b ^ (n + 1) := pow_nonneg (le_of_lt hb) _
    have hprod : (1 : ℝ) ≤ (1 + a ^ (n + 1)) * (1 + b ^ (n + 1)) := by
      nlinarith
    have hden : (1 : ℝ) ≤ Real.sqrt ((1 + a ^ (n + 1)) * (1 + b ^ (n + 1))) :=
      Real.one_le_sqrt.mpr hprod
    have hC_le : (if (n + 1) % 2 = 1 then a ^ (n + 1) else b ^ (n + 1)) ≤
        a ^ (n + 1) := by
      split_ifs with h
      · exact le_rfl
      · exact pow_le_pow_left₀ (le_of_lt hb) (le_of_lt hba) _
    have hC_nonneg : 0 ≤ (if (n + 1) % 2 = 1 then a ^ (n + 1) else b ^ (n + 1)) := by
      split_ifs with h
      · exact hpow
      · exact hbpow
    calc
      (if (n + 1) % 2 = 1 then a ^ (n + 1) else b ^ (n + 1)) /
          Real.sqrt ((1 + a ^ (n + 1)) * (1 + b ^ (n + 1)))
          ≤ (if (n + 1) % 2 = 1 then a ^ (n + 1) else b ^ (n + 1)) :=
            div_le_self hC_nonneg hden
      _ ≤ a ^ (n + 1) := hC_le

private lemma tendsto_log_nat_succ_div :
    Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have h := hdiv.comp hcast
  simpa [Function.comp_def] using h

private lemma tendsto_inv_nat_succ :
    Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma tendsto_lower (a : ℝ) (ha0 : 0 < a) :
    Tendsto (fun n : ℕ =>
      (a ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2)) ^ (1 / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 a) := by
  have hlogM := tendsto_log_nat_succ_div
  have hfun : ∀ n : ℕ,
      (a ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2)) ^ (1 / ((n + 1 : ℕ) : ℝ)) =
        Real.exp (Real.log a - 2 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
    intro n
    have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hxpos : 0 < a ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2) := by
      have : 0 < a ^ (n + 1) := pow_pos ha0 _
      positivity
    rw [Real.rpow_def_of_pos hxpos]
    congr 1
    have hlog : Real.log (a ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2)) =
        ((n + 1 : ℕ) : ℝ) * Real.log a - 2 * Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [Real.log_div (pow_ne_zero _ (ne_of_gt ha0)) (pow_ne_zero _ (ne_of_gt hmpos))]
      rw [Real.log_pow, Real.log_pow]
      norm_num
    rw [hlog]
    field_simp [hmpos.ne']
  have harg : Tendsto
      (fun n : ℕ => Real.log a - 2 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (Real.log a)) := by
    have h2 : Tendsto (fun n : ℕ => 2 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      simpa using hlogM.const_mul 2
    have h := tendsto_const_nhds (x := Real.log a).sub h2
    simpa using h
  have hexp : Tendsto
      (fun n : ℕ => Real.exp (Real.log a - 2 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))))
      atTop (𝓝 a) := by
    have hcomp := (Real.continuous_exp.tendsto (Real.log a)).comp harg
    simpa [Function.comp_def, Real.exp_log ha0] using hcomp
  exact Filter.Tendsto.congr (fun n => (hfun n).symm) hexp

private lemma tendsto_upper (a : ℝ) (ha0 : 0 < a) :
    Tendsto (fun n : ℕ =>
      (2 * a ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ (1 / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 a) := by
  have hlogM := tendsto_log_nat_succ_div
  have hone := tendsto_inv_nat_succ
  have hfun : ∀ n : ℕ,
      (2 * a ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ (1 / ((n + 1 : ℕ) : ℝ)) =
        Real.exp (Real.log a + Real.log 2 * (1 / ((n + 1 : ℕ) : ℝ)) -
          (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
    intro n
    have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hapow : 0 < a ^ (n + 1) := pow_pos ha0 _
    have hxpos : 0 < 2 * a ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hxpos]
    congr 1
    have hlog : Real.log (2 * a ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        Real.log 2 + ((n + 1 : ℕ) : ℝ) * Real.log a - Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [Real.log_div (by positivity) (ne_of_gt hmpos)]
      rw [Real.log_mul (by norm_num) (ne_of_gt hapow), Real.log_pow]
    rw [hlog]
    field_simp [hmpos.ne']
    ring
  have harg : Tendsto
      (fun n : ℕ => Real.log a + Real.log 2 * (1 / ((n + 1 : ℕ) : ℝ)) -
        (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (Real.log a)) := by
    have h2 : Tendsto (fun n : ℕ => Real.log 2 * (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using hone.const_mul (Real.log 2)
    have h3 : Tendsto (fun n : ℕ => Real.log a + Real.log 2 * (1 / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 (Real.log a + 0)) :=
      tendsto_const_nhds.add h2
    have h := h3.sub hlogM
    simpa using h
  have hexp : Tendsto
      (fun n : ℕ => Real.exp (Real.log a + Real.log 2 * (1 / ((n + 1 : ℕ) : ℝ)) -
        (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 a) := by
    have hcomp := (Real.continuous_exp.tendsto (Real.log a)).comp harg
    simpa [Function.comp_def, Real.exp_log ha0] using hcomp
  exact Filter.Tendsto.congr (fun n => (hfun n).symm) hexp

theorem p6_2 : p6_2_stmt := by
  intro a b hb hba ha1
  have ha0 : 0 < a := lt_trans hb hba
  have hb0 : 0 < b := hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun n : ℕ => term62 a b n ^ (1 / ((n + 1 : ℕ) : ℝ)))
    (g := fun n : ℕ =>
      (a ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2)) ^ (1 / ((n + 1 : ℕ) : ℝ)))
    (h := fun n : ℕ =>
      (2 * a ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ (1 / ((n + 1 : ℕ) : ℝ)))
    (tendsto_lower a ha0) (tendsto_upper a ha0) ?_ ?_
  · intro n
    have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hapow_pos : 0 < a ^ (n + 1) := pow_pos ha0 _
    have hbpow_pos : 0 < b ^ (n + 1) := pow_pos hb0 _
    have hLpos : 0 < a ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hLle : a ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2) ≤ term62 a b n := by
      unfold term62
      have hnonneg : 0 ≤ b ^ (n + 1) / (((n + 1 : ℕ) : ℝ)) := by positivity
      linarith
    exact Real.rpow_le_rpow (le_of_lt hLpos) hLle (by positivity)
  · intro n
    have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hmpos : 0 < ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hm1
    have hapow_pos : 0 < a ^ (n + 1) := pow_pos ha0 _
    have hbpow_pos : 0 < b ^ (n + 1) := pow_pos hb0 _
    have hterm_pos : 0 < term62 a b n := by
      unfold term62
      positivity
    have hb_pow_le : b ^ (n + 1) ≤ a ^ (n + 1) :=
      pow_le_pow_left₀ (le_of_lt hb0) (le_of_lt hba) _
    have hm_sq_ge : ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by
      nlinarith
    have h1 : a ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2) ≤
        a ^ (n + 1) / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hapow_pos) hmpos hm_sq_ge
    have h2 : b ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤
        a ^ (n + 1) / ((n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hb_pow_le hmpos.le
    have hle : term62 a b n ≤ 2 * a ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      unfold term62
      calc
        a ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2) + b ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
            ≤ a ^ (n + 1) / ((n + 1 : ℕ) : ℝ) + a ^ (n + 1) / ((n + 1 : ℕ) : ℝ) :=
              add_le_add h1 h2
        _ = 2 * a ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
          field_simp [hmpos.ne']
          ring
    exact Real.rpow_le_rpow (le_of_lt hterm_pos) hle (by positivity)

end

end awesome_exams.ma127.midterm.y2023_spring.p6

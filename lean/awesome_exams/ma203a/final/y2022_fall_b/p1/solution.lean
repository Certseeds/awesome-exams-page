module

public import awesome_exams.ma203a.final.y2022_fall_b.p1.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p1

open Filter
open scoped Topology

public section

/-- 由内部收敛给出收敛半径的下界。 -/
private lemma convRadius_lower {c : ℕ → ℝ} {R : ℝ}
    (h : ∀ x : ℝ, |x| < R → Summable (fun n : ℕ => ‖c n * x ^ n‖)) :
    ENNReal.ofReal R ≤ convRadius c := by
  apply le_sSup
  intro x hx
  have hpos : 0 < ENNReal.ofReal R := lt_of_le_of_lt zero_le hx
  have hR : 0 < R := ENNReal.ofReal_pos.mp hpos
  exact h x ((ENNReal.ofReal_lt_ofReal_iff hR).mp hx)

/-- 由外部通项不趋于零给出收敛半径的上界。 -/
private lemma convRadius_upper {c : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x : ℝ, R < |x| → ¬ Summable (fun n : ℕ => ‖c n * x ^ n‖)) :
    convRadius c ≤ ENNReal.ofReal R := by
  apply sSup_le
  intro r hr
  by_contra hcon
  push Not at hcon
  obtain ⟨a, haR0, har1, har2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hcon
  have hRa : R < a := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mp har1
  have ha0 : 0 < a := lt_of_le_of_lt hR hRa
  have hxr : ENNReal.ofReal |a| < r := by
    rw [abs_of_pos ha0]
    exact har2
  exact h a (by rwa [abs_of_pos ha0]) (hr a hxr)

private lemma coeff1_four_mul_add_one (m : ℕ) : coeff1 (4 * m + 1) = 1 := by
  have hsin : Real.sin (((4 * m + 1 : ℕ) : ℝ) * Real.pi / 2) = 1 := by
    rw [show ((4 * m + 1 : ℕ) : ℝ) * Real.pi / 2 =
        Real.pi / 2 + ((m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  exact hsin

theorem p1_1 : p1_1_stmt := by
  have hle : ENNReal.ofReal 1 ≤ convRadius coeff1 := by
    apply convRadius_lower
    intro x hx
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (abs_nonneg x) hx)
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    calc |coeff1 n| * |x| ^ n ≤ 1 * |x| ^ n := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg x) n)
          exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
      _ = |x| ^ n := by ring
  have hge : convRadius coeff1 ≤ ENNReal.ofReal 1 := by
    apply convRadius_upper (by norm_num)
    intro x hx hs
    have ht0 := hs.tendsto_atTop_zero
    have hk : StrictMono (fun m : ℕ => 4 * m + 1) :=
      strictMono_nat_of_lt_succ (fun m => by omega)
    have ht0' := ht0.comp hk.tendsto_atTop
    simp only [Function.comp_def] at ht0'
    have htinf : Tendsto (fun m : ℕ => ‖coeff1 (4 * m + 1) * x ^ (4 * m + 1)‖) atTop atTop := by
      have hpow : Tendsto (fun m : ℕ => |x| ^ (4 * m + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hx).comp hk.tendsto_atTop
      convert hpow using 1
      funext m
      simp [coeff1_four_mul_add_one]
    exact not_tendsto_nhds_of_tendsto_atTop htinf 0 ht0'
  have h1 : ENNReal.ofReal (1 : ℝ) = 1 := by simp
  rw [h1] at hle hge
  exact le_antisymm hge hle

private lemma coeff2_even_pos {n : ℕ} (hn : 1 ≤ n) :
    coeff2 (2 * n) = Real.exp (n : ℝ) + Real.exp (-(n : ℝ)) := by
  have hcond : (2 * n) % 2 = 0 ∧ 2 ≤ 2 * n := by omega
  rw [coeff2, ite_eq_left hcond]
  have hcast : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
  rw [hcast]

private lemma coeff2_odd {k : ℕ} (hk : k % 2 ≠ 0) : coeff2 k = 0 := by
  have hcond : ¬ (k % 2 = 0 ∧ 2 ≤ k) := by tauto
  simp only [coeff2, hcond, ↓reduceIte]

private lemma exp_neg_one_lt_sq {x : ℝ} (hx : Real.exp (-(1 : ℝ) / 2) < |x|) :
    Real.exp (-1) < x ^ 2 := by
  have habs2 : Real.exp (-(1 : ℝ) / 2) ^ 2 < |x| ^ 2 :=
    pow_lt_pow_left₀ hx (Real.exp_pos _).le (by norm_num : (2 : ℕ) ≠ 0)
  rw [← Real.exp_nat_mul, sq_abs] at habs2
  have harg : ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 := by norm_num
  rwa [harg] at habs2

private lemma sq_lt_exp_neg_one {x : ℝ} (hx : |x| < Real.exp (-(1 : ℝ) / 2)) :
    x ^ 2 < Real.exp (-1) := by
  have habs2 : |x| ^ 2 < Real.exp (-(1 : ℝ) / 2) ^ 2 :=
    pow_lt_pow_left₀ hx (abs_nonneg x) (by norm_num : (2 : ℕ) ≠ 0)
  rw [← Real.exp_nat_mul, sq_abs] at habs2
  have harg : ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 := by norm_num
  rwa [harg] at habs2

private lemma norm_x_pow_two_mul (x : ℝ) (n : ℕ) :
    ‖x ^ (2 * n)‖ = (x ^ 2) ^ n := by
  rw [norm_pow, Real.norm_eq_abs, pow_mul, sq_abs]

theorem p1_2 : p1_2_stmt := by
  have hR0 : 0 ≤ Real.exp (-(1 : ℝ) / 2) := (Real.exp_pos _).le
  have hle : ENNReal.ofReal (Real.exp (-(1 : ℝ) / 2)) ≤ convRadius coeff2 := by
    apply convRadius_lower
    intro x hx
    have hx2 : x ^ 2 < Real.exp (-1) := sq_lt_exp_neg_one hx
    set q : ℝ := Real.exp 1 * x ^ 2 with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by
      calc q = Real.exp 1 * x ^ 2 := hq
        _ < Real.exp 1 * Real.exp (-1) := mul_lt_mul_of_pos_left hx2 (Real.exp_pos 1)
        _ = 1 := by rw [← Real.exp_add]; norm_num
    have hgeom : Summable (fun n : ℕ => 2 * q ^ n) :=
      Summable.mul_left 2 (summable_geometric_of_lt_one hq0 hq1)
    have hsub : Summable ((fun k : ℕ => ‖coeff2 k * x ^ k‖) ∘ (fun n : ℕ => 2 * n)) := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hgeom
      dsimp only [Function.comp_apply]
      rcases n with _ | m
      · simp [coeff2]
      · rw [coeff2_even_pos (Nat.succ_le_succ (Nat.zero_le m)), norm_mul, norm_x_pow_two_mul]
        have hexp : Real.exp (-((m + 1 : ℕ) : ℝ)) ≤ Real.exp (((m + 1 : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (by push_cast; linarith)
        have hexp_pos := (Real.exp_pos (((m + 1 : ℕ) : ℝ))).le
        have hexp_nonneg : 0 ≤ Real.exp (((m + 1 : ℕ) : ℝ)) := (Real.exp_pos _).le
        have hexp_neg_nonneg : 0 ≤ Real.exp (-((m + 1 : ℕ) : ℝ)) := (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hexp_nonneg hexp_neg_nonneg)]
        have hq_pow : q ^ (m + 1) = Real.exp ((m + 1 : ℕ) : ℝ) * (x ^ 2) ^ (m + 1) := by
          rw [hq, mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
        calc (Real.exp ((m + 1 : ℕ) : ℝ) + Real.exp (-((m + 1 : ℕ) : ℝ))) * (x ^ 2) ^ (m + 1)
            ≤ (2 * Real.exp ((m + 1 : ℕ) : ℝ)) * (x ^ 2) ^ (m + 1) := by
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sq_nonneg x) _)
              linarith
          _ = 2 * q ^ (m + 1) := by rw [hq_pow]; ring
    have hinj : Function.Injective (fun n : ℕ => 2 * n) := by
      intro a b hab
      have : 2 * a = 2 * b := hab
      omega
    have hout : ∀ k ∉ Set.range (fun n : ℕ => 2 * n), ‖coeff2 k * x ^ k‖ = 0 := by
      intro k hk
      have hkodd : k % 2 ≠ 0 := by
        intro hk2
        apply hk
        refine ⟨k / 2, ?_⟩
        change 2 * (k / 2) = k
        omega
      rw [coeff2_odd hkodd, zero_mul, norm_zero]
    exact (hinj.summable_iff hout).mp hsub
  have hge : convRadius coeff2 ≤ ENNReal.ofReal (Real.exp (-(1 : ℝ) / 2)) := by
    apply convRadius_upper hR0
    intro x hx hs
    have hx2 : Real.exp (-1) < x ^ 2 := exp_neg_one_lt_sq hx
    have hq1 : 1 < Real.exp 1 * x ^ 2 := by
      calc 1 = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        _ < Real.exp 1 * x ^ 2 := mul_lt_mul_of_pos_left hx2 (Real.exp_pos 1)
    have ht0 := hs.tendsto_atTop_zero
    have hk : StrictMono (fun n : ℕ => 2 * n) :=
      strictMono_nat_of_lt_succ (fun n => by omega)
    have ht0' := ht0.comp hk.tendsto_atTop
    simp only [Function.comp_def] at ht0'
    have htinf : Tendsto (fun n : ℕ => ‖coeff2 (2 * n) * x ^ (2 * n)‖) atTop atTop := by
      have hpow : Tendsto (fun n : ℕ => (Real.exp 1 * x ^ 2) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hq1
      refine Filter.tendsto_atTop_mono' atTop ?_ hpow
      apply Filter.eventually_atTop.2
      refine ⟨1, ?_⟩
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      dsimp only
      rw [coeff2_even_pos (Nat.succ_le_succ (Nat.zero_le m)), norm_mul, norm_x_pow_two_mul]
      have hexp_pos : 0 < Real.exp (-((m + 1 : ℕ) : ℝ)) := Real.exp_pos _
      have hexp_nonneg : 0 ≤ Real.exp (((m + 1 : ℕ) : ℝ)) := (Real.exp_pos _).le
      have hq_pow : (Real.exp 1 * x ^ 2) ^ (m + 1) =
          Real.exp ((m + 1 : ℕ) : ℝ) * (x ^ 2) ^ (m + 1) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      rw [hq_pow, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hexp_nonneg hexp_pos.le)]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (sq_nonneg x) _)
    exact not_tendsto_nhds_of_tendsto_atTop htinf 0 ht0'
  exact le_antisymm hge hle

private lemma arctan_half_le_of_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y / 2 ≤ Real.arctan y := by
  have hmono : MonotoneOn (fun x : ℝ => Real.arctan x - x / 2) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact Real.continuous_arctan.sub (continuous_id.div_const 2) |>.continuousOn
    · intro z _
      exact ((Real.differentiableAt_arctan z).sub
        ((hasDerivAt_id' z).differentiableAt.div_const 2)).differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hder : deriv (fun x : ℝ => Real.arctan x - x / 2) z =
          1 / (1 + z ^ 2) - 1 / 2 := by
        have h1 : HasDerivAt (fun x : ℝ => Real.arctan x) (1 / (1 + z ^ 2)) z :=
          Real.hasDerivAt_arctan z
        have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) z :=
          (hasDerivAt_id' z).div_const 2
        exact (h1.sub h2).deriv
      rw [hder]
      have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
      have hden : 0 < 1 + z ^ 2 := by nlinarith [sq_nonneg z]
      have : (1 / 2 : ℝ) ≤ 1 / (1 + z ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
        nlinarith
      linarith
  have hval := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show y ∈ Set.Icc 0 1 from ⟨hy0, hy1⟩) hy0
  simp only [Real.arctan_zero] at hval
  change (0 : ℝ) - 0 / 2 ≤ Real.arctan y - y / 2 at hval
  linarith

theorem p1_3 : p1_3_stmt := by
  have hle : ENNReal.ofReal 4 ≤ convRadius coeff3 := by
    apply convRadius_lower
    intro x hx
    have hx' : |x| / 4 < 1 := by
      exact (div_lt_one (by norm_num : (0 : ℝ) < 4)).mpr hx
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (div_nonneg (abs_nonneg x) (by norm_num)) hx')
    have hypos : 0 < 1 / (4 : ℝ) ^ n := by positivity
    rw [norm_mul, norm_pow, Real.norm_eq_abs, coeff3,
      abs_of_nonneg (Real.arctan_nonneg.mpr hypos.le)]
    calc Real.arctan (1 / (4 : ℝ) ^ n) * |x| ^ n ≤ (1 / (4 : ℝ) ^ n) * |x| ^ n := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg x) n)
          exact Real.arctan_le_self hypos.le
      _ = (|x| / 4) ^ n := by
          rw [div_pow]
          simp [div_eq_mul_inv, mul_comm]
  have hge : convRadius coeff3 ≤ ENNReal.ofReal 4 := by
    apply convRadius_upper (by norm_num : (0 : ℝ) ≤ 4)
    intro x hx hs
    have hx4 : (1 : ℝ) < |x| / 4 := by linarith
    have habs_pos : 0 < |x| := lt_trans (by norm_num) hx
    have ht0 := hs.tendsto_atTop_zero
    have hpow : Tendsto (fun n : ℕ => (|x| / 4) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hx4
    have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (|x| / 4) ^ n) atTop atTop :=
      hpow.const_mul_atTop (by norm_num)
    have htinf : Tendsto (fun n : ℕ => ‖coeff3 n * x ^ n‖) atTop atTop := by
      refine Filter.tendsto_atTop_mono' atTop ?_ hhalf
      apply Filter.Eventually.of_forall
      intro n
      dsimp only
      have h4n : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hy0 : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ n := by positivity
      have hy1 : (1 : ℝ) / (4 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact h4n
      have harctan := arctan_half_le_of_le_one hy0 hy1
      rw [norm_mul, norm_pow, Real.norm_eq_abs, coeff3,
        abs_of_nonneg (Real.arctan_nonneg.mpr hy0)]
      have hnonneg : 0 ≤ |x| ^ n := pow_nonneg (abs_nonneg x) n
      calc (1 / 2 : ℝ) * (|x| / 4) ^ n = (1 / (4 : ℝ) ^ n / 2) * |x| ^ n := by
            rw [div_pow]
            ring
        _ ≤ Real.arctan (1 / (4 : ℝ) ^ n) * |x| ^ n :=
            mul_le_mul_of_nonneg_right harctan hnonneg
    exact not_tendsto_nhds_of_tendsto_atTop htinf 0 ht0
  have h4real : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  rw [h4real] at hle hge
  exact le_antisymm hge hle

end

end awesome_exams.ma203a.final.y2022_fall_b.p1

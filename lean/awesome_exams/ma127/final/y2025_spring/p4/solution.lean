module

public import awesome_exams.ma127.final.y2025_spring.p4.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2025_spring.p4

open Filter
open scoped Topology

public section

private lemma abs_term41_eq (n : ℕ) :
    |term41 n| = ((n : ℝ) + 1) ^ 3 * ((1 / 2 : ℝ) ^ (n + 1)) := by
  unfold term41
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hnpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos hpowpos]
  have hneg : |(-1 : ℝ)| = 1 := by norm_num
  rw [hneg, one_pow, one_mul, abs_of_nonneg hnpos]
  rw [show (1 / 2 : ℝ) ^ (n + 1) = 1 / (2 : ℝ) ^ (n + 1) by rw [one_div_pow]]
  field_simp [hpowpos.ne']

private lemma term41_abs_summable : Summable (fun n : ℕ => |term41 n|) := by
  have hgeo : Summable (fun n : ℕ => (n : ℝ) ^ 3 * ((1 / 2 : ℝ) ^ n)) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 (by norm_num)
  have hshift : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 3 * ((1 / 2 : ℝ) ^ (n + 1))) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 3 * ((1 / 2 : ℝ) ^ n)) 1).mpr hgeo
    simpa using h
  refine hshift.congr ?_
  intro n
  exact (abs_term41_eq n).symm

private lemma conditional_of_summable {f : ℕ → ℝ} (h : Summable f) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine Summable.mono_filter (f := f)
    (L₁ := SummationFilter.conditional ℕ)
    (L₂ := SummationFilter.unconditional ℕ) h ?_
  simpa using (SummationFilter.le_atTop : (SummationFilter.conditional ℕ).filter ≤ atTop)

private lemma abs_summable_conditional :
    Summable (fun n : ℕ => |term41 n|) (SummationFilter.conditional ℕ) :=
  conditional_of_summable term41_abs_summable

private lemma term41_summable_conditional :
    Summable term41 (SummationFilter.conditional ℕ) := by
  have hnorm : Summable (fun n : ℕ => ‖term41 n‖) := by
    simpa [Real.norm_eq_abs] using term41_abs_summable
  exact conditional_of_summable (Summable.of_norm hnorm)


private noncomputable def b2 (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))

private lemma b2_arg_ge_two (n : ℕ) : (2 : ℝ) ≤ (n : ℝ) + 2 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma b2_den_pos (n : ℕ) : 0 < ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  have hge := b2_arg_ge_two n
  have hlog : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  positivity

private lemma b2_pos (n : ℕ) : 0 < b2 n := by
  unfold b2
  exact one_div_pos.mpr (b2_den_pos n)

private lemma b2_nonneg (n : ℕ) : 0 ≤ b2 n := (b2_pos n).le

private lemma b2_antitone : Antitone b2 := by
  apply antitone_nat_of_succ_le
  intro n
  unfold b2
  have h1pos := b2_den_pos n
  have h2pos := b2_den_pos (n + 1)
  have hargle : (n : ℝ) + 2 ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    push_cast
    linarith
  have hlogpos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [b2_arg_ge_two n])
  have hlogle : Real.log ((n : ℝ) + 2) ≤ Real.log (((n + 1 : ℕ) : ℝ) + 2) :=
    Real.log_le_log (by linarith [b2_arg_ge_two n]) hargle
  have hdenle : ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) ≤
      (((n + 1 : ℕ) : ℝ) + 2) * Real.log (((n + 1 : ℕ) : ℝ) + 2) :=
    mul_le_mul hargle hlogle hlogpos.le (by linarith [b2_arg_ge_two (n + 1)])
  exact one_div_le_one_div_of_le h1pos hdenle

private lemma b2_mono_positive ⦃m n : ℕ⦄ (_hm : 0 < m) (hmn : m ≤ n) : b2 n ≤ b2 m :=
  b2_antitone hmn

private lemma b2_tendsto_zero : Tendsto b2 atTop (𝓝 (0 : ℝ)) := by
  have hcast0 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop (R := ℝ)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 hcast0
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hden : Tendsto (fun n : ℕ => ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) atTop atTop :=
    hcast.atTop_mul_atTop₀ hlog
  have hinv := Filter.Tendsto.inv_tendsto_atTop hden
  have hfun : b2 = fun n : ℕ => (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))⁻¹ := by
    funext n
    unfold b2
    rw [one_div]
  rw [hfun]
  exact hinv

private lemma term42_eq (n : ℕ) : term42 n = - ((-1 : ℝ) ^ n * b2 n) := by
  unfold term42 b2
  dsimp only
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  have hsign : (-1 : ℝ) ^ (n + 2 + 1) = -((-1 : ℝ) ^ n) := by
    rw [show n + 2 + 1 = n + 3 by omega, pow_add]
    norm_num
  rw [hsign, div_eq_mul_inv, one_div, neg_mul]

private lemma abs_term42_eq (n : ℕ) : |term42 n| = b2 n := by
  rw [term42_eq]
  have hpowabs : |(-1 : ℝ) ^ n| = 1 := by
    rw [abs_pow]
    norm_num
  rw [abs_neg, abs_mul, hpowabs, one_mul]
  exact abs_of_pos (b2_pos n)

private lemma conditional_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 l)) :
    Summable f (SummationFilter.conditional ℕ) := by
  refine ⟨l, ?_⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  simpa [Function.comp_def] using h

private lemma term42_converges : Converges4 term42 := by
  unfold Converges4
  obtain ⟨l, hl⟩ := b2_antitone.tendsto_alternating_series_of_tendsto_zero b2_tendsto_zero
  apply conditional_of_tendsto (l := -l)
  have hS : (fun N : ℕ => ∑ i ∈ Finset.range N, term42 i) =
      fun N : ℕ => -(∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * b2 i) := by
    funext N
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact term42_eq i
  rw [hS]
  simpa using hl.neg

private lemma cond_b2_lower (j : ℕ) (hj : 1 ≤ j) :
    (1 / (2 * Real.log 2)) * (1 / ((j : ℝ) + 1)) ≤ (2 : ℝ) ^ j * b2 (2 ^ j) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
    simpa using h
  have hXpos : 0 < (2 : ℝ) ^ j := lt_of_lt_of_le (by norm_num) hX2
  have hfrac1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ j / ((2 : ℝ) ^ j + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hlogX_pos : 0 < Real.log ((2 : ℝ) ^ j + 2) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((2 : ℝ) ^ j + 2) ≤ ((j : ℝ) + 1) * Real.log 2 := by
    have hXle : (2 : ℝ) ^ j + 2 ≤ (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ]
      nlinarith
    have h1 : Real.log ((2 : ℝ) ^ j + 2) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
      Real.log_le_log (by linarith) hXle
    have h2 : Real.log ((2 : ℝ) ^ (j + 1)) = ((j : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hfrac2 : 1 / (((j : ℝ) + 1) * Real.log 2) ≤ 1 / Real.log ((2 : ℝ) ^ j + 2) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact hlog_le
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hcalc : (1 / (2 * Real.log 2)) * (1 / ((j : ℝ) + 1)) =
      (1 / 2 : ℝ) * (1 / (((j : ℝ) + 1) * Real.log 2)) := by
    field_simp [hlog2.ne', hj1]
  calc (1 / (2 * Real.log 2)) * (1 / ((j : ℝ) + 1))
      = (1 / 2 : ℝ) * (1 / (((j : ℝ) + 1) * Real.log 2)) := hcalc
    _ ≤ ((2 : ℝ) ^ j / ((2 : ℝ) ^ j + 2)) *
          (1 / Real.log ((2 : ℝ) ^ j + 2)) :=
        mul_le_mul hfrac1 hfrac2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ j * b2 (2 ^ j) := by
        rw [b2]
        have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by
          push_cast
          ring
        rw [hcast]
        field_simp [hXpos.ne', hlogX_pos.ne']

private lemma summable_unconditional_of_conditional_of_nonneg {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (h : Summable f (SummationFilter.conditional ℕ)) : Summable f := by
  rw [summable_iff_not_tendsto_nat_atTop_of_nonneg hf]
  intro htop
  obtain ⟨A, hA⟩ := h
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hA
  exact not_tendsto_nhds_of_tendsto_atTop htop A hA

private lemma condensed_not_summable :
    ¬ Summable (fun k : ℕ => (2 : ℝ) ^ k * b2 (2 ^ k)) := by
  intro hcond
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hshift : Summable (fun k : ℕ => (2 : ℝ) ^ (k + 1) * b2 (2 ^ (k + 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ => (2 : ℝ) ^ k * b2 (2 ^ k)) 1).mpr hcond
  have ha_le : ∀ k : ℕ, (1 / (2 * Real.log 2)) * (1 / ((k : ℝ) + 2)) ≤
      (2 : ℝ) ^ (k + 1) * b2 (2 ^ (k + 1)) := by
    intro k
    have h := cond_b2_lower (k + 1) (by omega)
    have hidx : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rwa [hidx] at h
  have ha_summ : Summable (fun k : ℕ => (1 / (2 * Real.log 2)) * (1 / ((k : ℝ) + 2))) :=
    Summable.of_nonneg_of_le (fun k => by positivity) ha_le hshift
  have hc_summ : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) := by
    have h := ha_summ.mul_left (2 * Real.log 2)
    refine h.congr ?_
    intro k
    field_simp [hlog2.ne']
  have hb_summ' : Summable (fun k : ℕ => (1 : ℝ) / ((((k + 1 : ℕ) : ℝ) + 1))) := by
    refine hc_summ.congr ?_
    intro k
    congr 1
    push_cast
    ring
  have hf_summ : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) 1).mp hb_summ'
  have hnot : ¬ Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n : ℕ => by positivity)).mpr
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact hnot hf_summ

private lemma b2_not_summable_unconditional : ¬ Summable b2 := by
  intro hb
  have hcond := (summable_condensed_iff_of_nonneg b2_nonneg b2_mono_positive).mpr hb
  exact condensed_not_summable hcond

private lemma b2_not_summable_conditional :
    ¬ Summable b2 (SummationFilter.conditional ℕ) := by
  intro h
  exact b2_not_summable_unconditional
    (summable_unconditional_of_conditional_of_nonneg b2_nonneg h)

private lemma term42_not_abs :
    ¬ Summable (fun n : ℕ => |term42 n|) (SummationFilter.conditional ℕ) := by
  intro h
  have hb : Summable b2 (SummationFilter.conditional ℕ) := by
    refine h.congr ?_
    intro n
    exact abs_term42_eq n
  exact b2_not_summable_conditional hb


theorem p4_1 : p4_1_stmt := by
  unfold p4_1_stmt AbsolutelyConverges4 Converges4
  exact ⟨term41_summable_conditional, abs_summable_conditional⟩

theorem p4_2 : p4_2_stmt := by
  unfold p4_2_stmt ConditionallyConverges4
  exact ⟨term42_converges, term42_not_abs⟩

theorem p4 : p4_stmt := ⟨p4_1, p4_2⟩

end

end awesome_exams.ma127.final.y2025_spring.p4

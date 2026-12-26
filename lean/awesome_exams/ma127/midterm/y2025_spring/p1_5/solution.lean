module
public import awesome_exams.ma127.midterm.y2025_spring.p1_5.statement
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
set_option linter.style.header false
set_option linter.dupNamespace false
open Filter
open scoped Topology
namespace awesome_exams.ma127.midterm.y2025_spring.p1_5

@[expose] public section

private lemma conditional_tendsto_zero (f : ℕ → ℝ)
    (hf : Summable f (SummationFilter.conditional ℕ)) : Tendsto f atTop (𝓝 0) := by
  rcases hf with ⟨L, hL⟩
  have hpart : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 L) := by
    unfold HasSum at hL
    rw [SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at hL
    exact hL
  have hshift : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i) atTop (𝓝 L) := by
    have := hpart.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hdiff : Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (n + 1), f i) - ∑ i ∈ Finset.range n, f i) atTop (𝓝 0) := by
    have := hshift.sub hpart
    simpa using this
  have heq : (fun n : ℕ =>
      (∑ i ∈ Finset.range (n + 1), f i) - ∑ i ∈ Finset.range n, f i) = fun n => f n := by
    funext n
    rw [Finset.sum_range_succ]
    ring
  rwa [heq] at hdiff

private lemma abs_term15b (α : ℝ) (n : ℕ) :
    |term15b α n| = 1 / |(n : ℝ) + 1| ^ (2 - α) := by
  unfold term15b
  have hbase : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
  have hpos : (0 : ℝ) < (((n + 1 : ℕ) : ℝ)) ^ (2 - α) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Real.rpow_pos_of_pos hbase _
  have habsnum : |(-1 : ℝ) ^ (n + 1)| = 1 := by
    rw [abs_pow]
    norm_num
  have hcast2 : (((n + 1 : ℕ) : ℝ)) ^ (2 - α) = ((n : ℝ) + 1) ^ (2 - α) := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [abs_div, habsnum, abs_of_pos hpos, hcast2, abs_of_pos hbase]

private lemma abs_term15a (α : ℝ) (n : ℕ) :
    |term15a α n| = Real.sqrt (((n + 1 : ℕ) : ℝ) + 2025) *
        |Real.sin (1 / (((n + 1 : ℕ) : ℝ) ^ α))| := by
  unfold term15a
  have hsqrt : 0 ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) + 2025) := Real.sqrt_nonneg _
  have habsnum : |(-1 : ℝ) ^ (n + 1)| = 1 := by
    rw [abs_pow]
    norm_num
  rw [abs_mul, abs_mul, habsnum, one_mul, abs_of_nonneg hsqrt]

theorem p1_5 : p1_5_stmt := by
  intro α hA hB hBnotabs
  have hterm0 : Tendsto (fun n : ℕ => term15b α n) atTop (𝓝 0) :=
    conditional_tendsto_zero _ hB
  have habs0 : Tendsto (fun n : ℕ => |term15b α n|) atTop (𝓝 0) := by
    have := hterm0.norm
    simpa [Real.norm_eq_abs] using this
  have hαlt2 : α < 2 := by
    by_contra hnot
    have hge2 : 2 ≤ α := by linarith
    have hlt1 : ∀ᶠ n in atTop, |term15b α n| < 1 := by
      have := (Metric.tendsto_nhds.mp habs0) 1 one_pos
      simpa [Real.dist_eq] using this
    rw [eventually_atTop] at hlt1
    obtain ⟨N, hN⟩ := hlt1
    have hgeN : 1 ≤ |term15b α N| := by
      rw [abs_term15b, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) (2 - α))]
      have hle : ((N : ℝ) + 1) ^ (2 - α) ≤ 1 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
        have h := Real.rpow_le_rpow_of_exponent_le (x := (N : ℝ) + 1)
            (y := 2 - α) (z := 0) h1 (by linarith)
        simpa using h
      linarith
    have := hN N le_rfl
    linarith
  have hαge1 : 1 ≤ α := by
    by_contra hnot
    have hlt1 : α < 1 := by linarith
    have hsum_b : Summable (fun n : ℕ => |term15b α n|) := by
      have h := (Real.summable_one_div_nat_add_rpow 1 (2 - α)).mpr (by linarith)
      exact h.congr fun n => (abs_term15b α n).symm
    exact hBnotabs hsum_b
  have h32 : 3 / 2 < α := by
    by_contra hnot
    have hαle : α ≤ 3 / 2 := by linarith
    have hbound : ∀ n : ℕ, (1 / Real.pi) * (1 / ((n : ℝ) + 1)) ≤ |term15a α n| := by
      intro n
      set b : ℝ := ((n + 1 : ℕ) : ℝ) with hbdef
      have hbeq : b = (n : ℝ) + 1 := by
        rw [hbdef]
        push_cast
        ring
      have hb1 : (1 : ℝ) ≤ b := by
        rw [hbeq]
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hbpos : (0 : ℝ) < b := by linarith
      have hbαpos : (0 : ℝ) < b ^ α := Real.rpow_pos_of_pos hbpos α
      have hxnonneg : (0 : ℝ) ≤ 1 / b ^ α := div_nonneg zero_le_one hbαpos.le
      have hxle1 : 1 / b ^ α ≤ 1 := by
        rw [div_le_one hbαpos]
        exact Real.one_le_rpow hb1 (by linarith)
      have hxlepi : 1 / b ^ α ≤ Real.pi / 2 := by
        have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by nlinarith [Real.pi_gt_three]
        linarith
      have hsinlow : 2 / Real.pi * (1 / b ^ α) ≤ Real.sin (1 / b ^ α) :=
        Real.mul_le_sin hxnonneg hxlepi
      have hsin_nonneg : 0 ≤ Real.sin (1 / b ^ α) := by
        have hcoef : (0 : ℝ) ≤ 2 / Real.pi := by positivity
        exact le_trans (mul_nonneg hcoef hxnonneg) hsinlow
      have hsqrtsqrt : Real.sqrt b ≤ Real.sqrt (b + 2025) :=
        Real.sqrt_le_sqrt (by linarith)
      have hstep1 : Real.sqrt b * (2 / Real.pi * (1 / b ^ α)) ≤
          Real.sqrt (b + 2025) * Real.sin (1 / b ^ α) :=
        mul_le_mul hsqrtsqrt hsinlow (mul_nonneg (by positivity) hxnonneg)
          (Real.sqrt_nonneg _)
      have hsqrt_rpow : Real.sqrt b = b ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow b
      have hrpow_ge : b ^ (-1 : ℝ) ≤ b ^ (1 / 2 - α) := by
        exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
      have hneg_eq : b ^ (-1 : ℝ) = 1 / b := by
        rw [Real.rpow_neg hbpos.le, Real.rpow_one, one_div]
      have hmid_eq : (2 / Real.pi) * b ^ (1 / 2 - α) =
          Real.sqrt b * (2 / Real.pi * (1 / b ^ α)) := by
        rw [hsqrt_rpow, Real.rpow_sub hbpos (1 / 2 : ℝ) α]
        field_simp [hbαpos.ne']
      have hpi_le : (1 / Real.pi) * (1 / b) ≤ (2 / Real.pi) * (1 / b) := by
        have hpi : (1 / Real.pi : ℝ) ≤ 2 / Real.pi := by
          have hp := Real.pi_pos
          rw [div_le_div_iff₀ hp hp]
          nlinarith [hp]
        exact mul_le_mul_of_nonneg_right hpi (by positivity)
      calc (1 / Real.pi) * (1 / ((n : ℝ) + 1))
          = (1 / Real.pi) * (1 / b) := by rw [hbeq]
        _ ≤ (2 / Real.pi) * (1 / b) := hpi_le
        _ = (2 / Real.pi) * b ^ (-1 : ℝ) := by rw [hneg_eq]
        _ ≤ (2 / Real.pi) * b ^ (1 / 2 - α) :=
              mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
        _ = Real.sqrt b * (2 / Real.pi * (1 / b ^ α)) := hmid_eq
        _ ≤ Real.sqrt (b + 2025) * Real.sin (1 / b ^ α) := hstep1
        _ = |term15a α n| := by
              rw [abs_term15a, abs_of_nonneg hsin_nonneg]
    have hg_sum : Summable (fun n : ℕ => (1 / Real.pi) * (1 / ((n : ℝ) + 1))) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hbound hA
    have hsum1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
      have h := Summable.mul_left Real.pi hg_sum
      refine h.congr ?_
      intro n
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    have hsum1' : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      refine hsum1.congr ?_
      intro n
      push_cast
      ring
    have hsum0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
      (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 1).mp hsum1'
    exact Real.not_summable_one_div_natCast hsum0
  exact ⟨h32, hαlt2⟩
end

end awesome_exams.ma127.midterm.y2025_spring.p1_5

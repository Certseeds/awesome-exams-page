module

public import awesome_exams.ma203a.final.y2022_fall_b.p3.statement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma203a.final.y2022_fall_b.p3

@[expose] public section

/-- 余弦部分和的一致界：$|\sum_{j<N} \cos j| \le 1/\sin(1/2)$。 -/
private lemma abs_cos_sum_le (N : ℕ) :
    |∑ j ∈ Finset.range N, Real.cos (j : ℝ)| ≤ 1 / Real.sin (1 / 2 : ℝ) := by
  have hpi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have htel : 2 * Real.sin (1 / 2 : ℝ) * (∑ j ∈ Finset.range N, Real.cos (j : ℝ)) =
      Real.sin ((N : ℝ) - 1 / 2) + Real.sin (1 / 2 : ℝ) := by
    have step : ∀ j : ℕ, 2 * Real.sin (1 / 2 : ℝ) * Real.cos (j : ℝ) =
        Real.sin ((j : ℝ) + 1 / 2) - Real.sin ((j : ℝ) - 1 / 2) := by
      intro j
      have h := Real.sin_sub_sin ((j : ℝ) + 1 / 2) ((j : ℝ) - 1 / 2)
      rw [show ((j : ℝ) + 1 / 2 + ((j : ℝ) - 1 / 2)) / 2 = (j : ℝ) by ring,
        show ((j : ℝ) + 1 / 2 - ((j : ℝ) - 1 / 2)) / 2 = (1 / 2 : ℝ) by ring] at h
      linarith
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range N, 2 * Real.sin (1 / 2 : ℝ) * Real.cos (j : ℝ)
        = ∑ j ∈ Finset.range N,
            (Real.sin (((j + 1 : ℕ) : ℝ) - 1 / 2) - Real.sin ((j : ℝ) - 1 / 2)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hstep := step j
          push_cast
          rw [show (j : ℝ) + 1 - 1 / 2 = (j : ℝ) + 1 / 2 by ring]
          exact hstep
      _ = Real.sin ((N : ℝ) - 1 / 2) - Real.sin ((0 : ℕ) - 1 / 2 : ℝ) := by
          simpa using Finset.sum_range_sub (fun k : ℕ => Real.sin ((k : ℝ) - 1 / 2)) N
      _ = Real.sin ((N : ℝ) - 1 / 2) + Real.sin (1 / 2 : ℝ) := by
          norm_num [Real.sin_neg]
  have habs : |2 * Real.sin (1 / 2 : ℝ)| * |∑ j ∈ Finset.range N, Real.cos (j : ℝ)| ≤ 2 := by
    rw [← abs_mul, htel]
    calc |Real.sin ((N : ℝ) - 1 / 2) + Real.sin (1 / 2 : ℝ)|
        ≤ |Real.sin ((N : ℝ) - 1 / 2)| + |Real.sin (1 / 2 : ℝ)| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  rw [abs_of_pos (by linarith : 0 < 2 * Real.sin (1 / 2 : ℝ))] at habs
  rw [le_div_iff₀ hsin_pos]
  nlinarith

/-- 平移余弦部分和的一致界。 -/
private lemma abs_cos_sum_shift_le (N : ℕ) :
    |∑ i ∈ Finset.range N, Real.cos ((i + 1 : ℕ) : ℝ)| ≤
      1 / Real.sin (1 / 2 : ℝ) + 1 := by
  have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsplit : (∑ i ∈ Finset.range (N + 1), Real.cos (i : ℝ)) =
      1 + ∑ i ∈ Finset.range N, Real.cos ((i + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ']
    simp [Nat.cast_add, Nat.cast_one, add_comm]
  have hbound := abs_cos_sum_le (N + 1)
  rw [hsplit] at hbound
  have h1 := neg_abs_le (1 + ∑ i ∈ Finset.range N, Real.cos ((i + 1 : ℕ) : ℝ))
  have h2 := le_abs_self (1 + ∑ i ∈ Finset.range N, Real.cos ((i + 1 : ℕ) : ℝ))
  rw [abs_le]
  constructor <;> linarith

/-- 系数 $b_k = \ln(k+2022)/k$。 -/
private noncomputable def b (k : ℕ) : ℝ :=
  Real.log ((k : ℝ) + 2022) / (k : ℝ)

private lemma b_pos {k : ℕ} (hk : 1 ≤ k) : 0 < b k := by
  unfold b
  apply div_pos _ (by exact_mod_cast (by omega : 0 < k))
  apply Real.log_pos
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

private lemma b_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : b n ≤ b m := by
  have hanti : AntitoneOn (fun t : ℝ => Real.log (t + 2022) / t) (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · intro x hx
      have hx1 : (1 : ℝ) ≤ x := hx
      apply ContinuousAt.continuousWithinAt
      exact ((continuousAt_id.add continuousAt_const).log (by simp; linarith)).div
        continuousAt_id (by simp; linarith)
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : (1 : ℝ) < x := hx
      have hne : x + 2022 ≠ 0 := by linarith
      have h1 := ((hasDerivAt_id' (x := x)).add_const (2022 : ℝ)).log hne
      have h2 := h1.div (hasDerivAt_id' (x := x)) (by linarith)
      exact h2.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : (1 : ℝ) < x := hx
      have hx0 : (0 : ℝ) < x := by linarith
      have hlog : (2 : ℝ) < Real.log (x + 2022) := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]
        have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
        have hpos : 0 < Real.exp 1 := Real.exp_pos 1
        have hsq : Real.exp 1 * Real.exp 1 < 9 := by nlinarith
        have hexp2 : Real.exp 1 * Real.exp 1 < x + 2022 := by linarith
        rw [← Real.exp_add] at hexp2
        norm_num at hexp2
        exact hexp2
      have hder : deriv (fun t : ℝ => Real.log (t + 2022) / t) x =
          ((x / (x + 2022)) - Real.log (x + 2022)) / x ^ 2 := by
        have h1 := ((hasDerivAt_id' (x := x)).add_const (2022 : ℝ)).log (by linarith)
        have h2 := h1.div (hasDerivAt_id' (x := x)) (by linarith)
        convert h2.deriv using 1
        field_simp
      rw [hder]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have hratio : x / (x + 2022) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
  apply hanti
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact this
  · change (1 : ℝ) ≤ (n : ℝ)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  · exact_mod_cast hmn

/-- 尾段和绝对值估计。 -/
private lemma tail_dist_le {M K : ℕ} (hM : 1 ≤ M) (hMK : M ≤ K) :
    dist (∑ n ∈ Finset.range K, term (n + 1)) (∑ n ∈ Finset.range M, term (n + 1)) ≤
      8 * b M * (1 / Real.sin (1 / 2 : ℝ)) := by
  have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hC : 0 < 1 / Real.sin (1 / 2 : ℝ) := by positivity
  by_cases hMK_eq : M = K
  · subst hMK_eq
    rw [dist_self]
    have := b_pos hM
    positivity
  have hMKlt : M < K := by omega
  have hMleKm1 : M ≤ K - 1 := Nat.le_sub_one_of_lt hMKlt
  set f : ℕ → ℝ := fun n => b (n + 1) with hf_def
  set g : ℕ → ℝ := fun n => Real.cos ((n + 1 : ℕ) : ℝ) with hg_def
  set G : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, g i with hG_def
  have hf_pos : ∀ n : ℕ, 0 < f n := fun n => b_pos (by omega)
  have hf_mono : ∀ n : ℕ, f (n + 1) ≤ f n := fun n => b_antitone (by omega) (by omega)
  have hf_le : ∀ {m n : ℕ}, M ≤ m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    have : b (n + 1) ≤ b (m + 1) := b_antitone (by omega) (by omega)
    exact this
  have hG_bound : ∀ n : ℕ, |G n| ≤ 1 / Real.sin (1 / 2 : ℝ) + 1 := fun n => abs_cos_sum_shift_le n
  have hC1 : (1 : ℝ) ≤ 1 / Real.sin (1 / 2 : ℝ) := by
    rw [le_div_iff₀ hsin_pos]
    have : Real.sin (1 / 2 : ℝ) ≤ 1 := Real.sin_le_one _
    linarith
  have hterm_eq : ∀ n : ℕ, term (n + 1) = f n * g n := by
    intro n
    simp only [term, f, g, b]
    ring
  have hdiff : (∑ n ∈ Finset.range K, term (n + 1)) - (∑ n ∈ Finset.range M, term (n + 1)) =
      ∑ i ∈ Finset.Ico M K, f i * g i := by
    simp_rw [hterm_eq]
    rw [← Finset.sum_range_add_sum_Ico (f := fun i => f i * g i) hMK]
    ring
  have hbp := Finset.sum_Ico_by_parts f g hMKlt
  simp only [smul_eq_mul] at hbp
  rw [Real.dist_eq, hdiff, hbp]
  have hbK1 : 0 < f (K - 1) := hf_pos _
  have hbM : 0 < f M := hf_pos _
  have hsum1 : |∑ i ∈ Finset.Ico M (K - 1), (f (i + 1) - f i) * G (i + 1)| ≤
      (f M - f (K - 1)) * (1 / Real.sin (1 / 2 : ℝ) + 1) := by
    calc |∑ i ∈ Finset.Ico M (K - 1), (f (i + 1) - f i) * G (i + 1)|
        ≤ ∑ i ∈ Finset.Ico M (K - 1), |(f (i + 1) - f i) * G (i + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico M (K - 1), (f i - f (i + 1)) * (1 / Real.sin (1 / 2 : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hmono := hf_mono i
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hmono)]
          have hpos : 0 ≤ -(f (i + 1) - f i) := by linarith
          have hG := hG_bound (i + 1)
          nlinarith
      _ = (f M - f (K - 1)) * (1 / Real.sin (1 / 2 : ℝ) + 1) := by
          rw [← Finset.sum_mul]
          congr 1
          have htelesc' : ∀ L : ℕ, M ≤ L → ∑ i ∈ Finset.Ico M L, (f i - f (i + 1)) = f M - f L := by
            intro L hL
            induction L, hL using Nat.le_induction with
            | base => simp
            | succ n hn ih =>
                rw [Finset.sum_Ico_succ_top hn, ih]
                ring
          rw [htelesc' (K - 1) hMleKm1]
  have hterm1 : |f (K - 1) * G K| ≤ f (K - 1) * (1 / Real.sin (1 / 2 : ℝ) + 1) := by
    rw [abs_mul, abs_of_pos hbK1]
    exact mul_le_mul_of_nonneg_left (hG_bound K) (le_of_lt hbK1)
  have hterm2 : |f M * G M| ≤ f M * (1 / Real.sin (1 / 2 : ℝ) + 1) := by
    rw [abs_mul, abs_of_pos hbM]
    exact mul_le_mul_of_nonneg_left (hG_bound M) (le_of_lt hbM)
  calc |f (K - 1) * G K - f M * G M - ∑ i ∈ Finset.Ico M (K - 1), (f (i + 1) - f i) * G (i + 1)|
      ≤ |f (K - 1) * G K - f M * G M| +
        |∑ i ∈ Finset.Ico M (K - 1), (f (i + 1) - f i) * G (i + 1)| := abs_sub _ _
    _ ≤ (|f (K - 1) * G K| + |f M * G M|) + (f M - f (K - 1)) * (1 / Real.sin (1 / 2 : ℝ) + 1) := by
        have hsub := abs_sub (f (K - 1) * G K) (f M * G M)
        linarith
    _ ≤ f (K - 1) * (1 / Real.sin (1 / 2 : ℝ) + 1) + f M * (1 / Real.sin (1 / 2 : ℝ) + 1) +
        (f M - f (K - 1)) * (1 / Real.sin (1 / 2 : ℝ) + 1) :=
      add_le_add (add_le_add hterm1 hterm2) (le_refl _)
    _ = 2 * f M * (1 / Real.sin (1 / 2 : ℝ) + 1) := by ring
    _ ≤ 8 * b M * (1 / Real.sin (1 / 2 : ℝ)) := by
        have hMpos : 0 < b M := b_pos hM
        have hfMle : f M ≤ b M := b_antitone hM (by omega)
        have hC' : (0 : ℝ) ≤ 1 / Real.sin (1 / 2 : ℝ) := le_of_lt hC
        have hMf : 0 ≤ f M := by
          have := b_pos (k := M + 1) (by omega)
          exact le_of_lt this
        nlinarith

private lemma tendsto_b_atTop : Filter.Tendsto b Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / (1 * x + 0))
      Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log (x + 2022) / (x + 2022))
      Filter.atTop (nhds 0) := by
    have hshift : Filter.Tendsto (fun x : ℝ => x + 2022) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 2022 Filter.tendsto_id
    have hcomp := h1.comp hshift
    apply hcomp.congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp
  have h3 : Filter.Tendsto (fun M : ℕ => Real.log ((M : ℝ) + 2022) / ((M : ℝ) + 2022))
      Filter.atTop (nhds 0) := h2.comp tendsto_natCast_atTop_atTop
  have h4 : Filter.Tendsto (fun M : ℕ => ((M : ℝ) + 2022) / (M : ℝ)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun M : ℕ => (M : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul := (hinv.const_mul (2022 : ℝ)).const_add 1
    rw [mul_zero, add_zero] at hmul
    apply hmul.congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with M hM
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    field_simp
  have hmul := h3.mul h4
  rw [zero_mul] at hmul
  apply hmul.congr
  intro M
  by_cases hM0 : M = 0
  · subst hM0
    simp [b]
  · have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    have hsum : (M : ℝ) + 2022 ≠ 0 := by positivity
    simp only [b]
    field_simp

theorem p3 : p3_stmt := by
  have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hC : 0 < 1 / Real.sin (1 / 2 : ℝ) := by positivity
  have hCauchy : CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range N, term (n + 1)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hTend : Filter.Tendsto (fun M : ℕ => 8 * b M * (1 / Real.sin (1 / 2 : ℝ)))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_b_atTop.const_mul (8 : ℝ)).mul_const (1 / Real.sin (1 / 2 : ℝ))
      simpa using h
    obtain ⟨N₀, hN₀⟩ := (hTend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max N₀ 1, ?_⟩
    intro m hm n hn
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]
      exact lt_of_le_of_lt (tail_dist_le (by omega) hmn) (hN₀ m (by omega))
    · exact lt_of_le_of_lt (tail_dist_le (by omega) hnm) (hN₀ n (by omega))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  exact ⟨L, hL⟩

end

end awesome_exams.ma203a.final.y2022_fall_b.p3

module

public import awesome_exams.ma203a.final.y2022_fall_a.p5.statement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_a.p5

@[expose] public section

/-- 正弦部分和的一致上界：在 $x \in [\delta, \pi/2]$ 上，
$|\sum_{j<N} \sin(jx)| \le 1/\sin(\delta/2)$。 -/
private lemma abs_sin_sum_le {δ x : ℝ} (hδ : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hx : x ∈ Set.Icc δ (Real.pi / 2)) (N : ℕ) :
    |∑ j ∈ Finset.range N, Real.sin (j * x)| ≤ 1 / Real.sin (δ / 2) := by
  have hpi := Real.pi_pos
  have hx2 : x / 2 ≤ Real.pi / 4 := by linarith [hx.2]
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (δ / 2) ≤ Real.sin (x / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hx.1])
  have htel : 2 * Real.sin (x / 2) * (∑ j ∈ Finset.range N, Real.sin (j * x)) =
      Real.cos (x / 2) - Real.cos ((N : ℝ) * x - x / 2) := by
    have step : ∀ j : ℕ, 2 * Real.sin (x / 2) * Real.sin (j * x) =
        Real.cos ((j : ℝ) * x - x / 2) - Real.cos (((j : ℝ) + 1) * x - x / 2) := by
      intro j
      have e1 : ((j : ℝ) * x - x / 2 + (((j : ℝ) + 1) * x - x / 2)) / 2 = (j : ℝ) * x := by ring
      have e2 : ((j : ℝ) * x - x / 2 - (((j : ℝ) + 1) * x - x / 2)) / 2 = -(x / 2) := by ring
      rw [Real.cos_sub_cos, e1, e2, Real.sin_neg]
      ring
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range N, 2 * Real.sin (x / 2) * Real.sin (j * x)
        = ∑ j ∈ Finset.range N, (Real.cos ((j : ℝ) * x - x / 2) -
            Real.cos (((j + 1 : ℕ) : ℝ) * x - x / 2)) := by
          apply Finset.sum_congr rfl
          intro j _
          simpa using step j
      _ = Real.cos ((0 : ℕ) * x - x / 2) - Real.cos ((N : ℝ) * x - x / 2) := by
          simpa using Finset.sum_range_sub' (fun k : ℕ => Real.cos ((k : ℝ) * x - x / 2)) N
      _ = Real.cos (x / 2) - Real.cos ((N : ℝ) * x - x / 2) := by norm_num
  have habs : |2 * Real.sin (x / 2)| * |∑ j ∈ Finset.range N, Real.sin (j * x)| ≤ 2 := by
    rw [← abs_mul, htel]
    calc |Real.cos (x / 2) - Real.cos ((N : ℝ) * x - x / 2)|
        ≤ |Real.cos (x / 2)| + |Real.cos ((N : ℝ) * x - x / 2)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hpos2 : 0 < 2 * Real.sin (x / 2) := by linarith
  rw [abs_of_pos hpos2] at habs
  rw [le_div_iff₀ hsin_pos]
  have hmul : 2 * Real.sin (δ / 2) * |∑ j ∈ Finset.range N, Real.sin (j * x)| ≤
      2 * Real.sin (x / 2) * |∑ j ∈ Finset.range N, Real.sin (j * x)| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith
  nlinarith

/-- 求和分部积分形式的尾段绝对值估计。 -/
private lemma tail_dist_le {δ x : ℝ} (hδ : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hx : x ∈ Set.Icc δ (Real.pi / 2)) {M K : ℕ} (hM : 1 ≤ M) (hMK : M ≤ K) :
    dist (partialSum K x) (partialSum M x) ≤
      2 * (1 + (M : ℝ) * δ)⁻¹ * (1 / Real.sin (δ / 2)) := by
  have hpi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hC : 0 < 1 / Real.sin (δ / 2) := by positivity
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hMδ : 0 < 1 + (M : ℝ) * δ := by
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith [mul_nonneg hM0 (le_of_lt hδ)]
  by_cases hMK_eq : M = K
  · subst hMK_eq
    rw [dist_self]
    positivity
  have hden_pos : ∀ n : ℕ, M ≤ n → 0 < 1 + (n : ℝ) * x := by
    intro n hn
    have hMn : (M : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hxn : (M : ℝ) * δ ≤ (n : ℝ) * x := by
      have h1 : (M : ℝ) * δ ≤ (M : ℝ) * x := mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg M)
      have h2 : (M : ℝ) * x ≤ (n : ℝ) * x := mul_le_mul_of_nonneg_right hMn hx0
      linarith
    linarith
  set b : ℕ → ℝ := fun n => (1 + (n : ℝ) * x)⁻¹ with hb_def
  set G : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, Real.sin (i * x) with hG_def
  have hb_pos : ∀ n : ℕ, M ≤ n → 0 < b n := by
    intro n hn
    exact inv_pos.mpr (hden_pos n hn)
  have hb_mono : ∀ i : ℕ, M ≤ i → b (i + 1) ≤ b i := by
    intro i hi
    have hbi := hden_pos i hi
    have hbi1 := hden_pos (i + 1) (by omega)
    have hstep : 1 + (i : ℝ) * x ≤ 1 + ((i + 1 : ℕ) : ℝ) * x := by
      push_cast
      nlinarith
    change (1 + ((i + 1 : ℕ) : ℝ) * x)⁻¹ ≤ (1 + (i : ℝ) * x)⁻¹
    exact (inv_le_inv₀ hbi1 hbi).mpr hstep
  have hb_le : ∀ i : ℕ, M ≤ i → b i ≤ b M := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact le_refl _
    | succ n hn ih => exact le_trans (hb_mono n hn) ih
  have hMK1 : M ≤ K - 1 := Nat.le_sub_one_of_lt (by omega)
  have hsplit : partialSum K x - partialSum M x =
      ∑ n ∈ Finset.Ico M K, f n x := by
    unfold partialSum
    rw [← Finset.sum_range_add_sum_Ico _ hMK]
    ring
  have hic : ∀ n ∈ Finset.Ico M K, f n x = b n • Real.sin (n * x) := by
    intro n hn
    simp [f, b, div_eq_mul_inv, smul_eq_mul, mul_comm]
  have hbp := Finset.sum_Ico_by_parts b (fun n => Real.sin (n * x)) (by omega : M < K)
  simp only [smul_eq_mul] at hbp
  have habs_eq : |partialSum K x - partialSum M x| =
      |b (K - 1) * G K - b M * G M -
        ∑ i ∈ Finset.Ico M (K - 1), (b (i + 1) - b i) * G (i + 1)| := by
    rw [hsplit, Finset.sum_congr rfl hic]
    simp only [smul_eq_mul]
    rw [hbp]
  rw [Real.dist_eq, habs_eq]
  have hsum1 : |∑ i ∈ Finset.Ico M (K - 1), (b (i + 1) - b i) * G (i + 1)| ≤
      (b M - b (K - 1)) * (1 / Real.sin (δ / 2)) := by
    calc |∑ i ∈ Finset.Ico M (K - 1), (b (i + 1) - b i) * G (i + 1)|
        ≤ ∑ i ∈ Finset.Ico M (K - 1), |(b (i + 1) - b i) * G (i + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico M (K - 1), (b i - b (i + 1)) * (1 / Real.sin (δ / 2)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hiM : M ≤ i := (Finset.mem_Ico.mp hi).1
          have hmono := hb_mono i hiM
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hmono)]
          have hpos : 0 ≤ -(b (i + 1) - b i) := by linarith
          have hG := abs_sin_sum_le hδ hδpi hx (i + 1)
          change |G (i + 1)| ≤ 1 / Real.sin (δ / 2) at hG
          have := mul_le_mul_of_nonneg_left hG hpos
          nlinarith
      _ = (b M - b (K - 1)) * (1 / Real.sin (δ / 2)) := by
          rw [← Finset.sum_mul]
          congr 1
          have htelesc' : ∀ L : ℕ, M ≤ L → ∑ i ∈ Finset.Ico M L, (b i - b (i + 1)) = b M - b L := by
            intro L hL
            induction L, hL using Nat.le_induction with
            | base => simp
            | succ n hn ih =>
                rw [Finset.sum_Ico_succ_top hn, ih]
                ring
          have htelesc := htelesc' (K - 1) hMK1
          rw [htelesc]
  have hterm1 : |b (K - 1) * G K| ≤ b (K - 1) * (1 / Real.sin (δ / 2)) := by
    rw [abs_mul, abs_of_pos (hb_pos (K - 1) hMK1)]
    have hG := abs_sin_sum_le hδ hδpi hx K
    change |G K| ≤ 1 / Real.sin (δ / 2) at hG
    exact mul_le_mul_of_nonneg_left hG (le_of_lt (hb_pos (K - 1) hMK1))
  have hterm2 : |b M * G M| ≤ b M * (1 / Real.sin (δ / 2)) := by
    rw [abs_mul, abs_of_pos (hb_pos M (le_refl M))]
    have hG := abs_sin_sum_le hδ hδpi hx M
    change |G M| ≤ 1 / Real.sin (δ / 2) at hG
    exact mul_le_mul_of_nonneg_left hG (le_of_lt (hb_pos M (le_refl M)))
  calc |b (K - 1) * G K - b M * G M -
        ∑ i ∈ Finset.Ico M (K - 1), (b (i + 1) - b i) * G (i + 1)|
      ≤ |b (K - 1) * G K - b M * G M| +
        |∑ i ∈ Finset.Ico M (K - 1), (b (i + 1) - b i) * G (i + 1)| := abs_sub _ _
    _ ≤ (|b (K - 1) * G K| + |b M * G M|) + (b M - b (K - 1)) * (1 / Real.sin (δ / 2)) := by
        have hsub := abs_sub (b (K - 1) * G K) (b M * G M)
        linarith [hsum1]
    _ ≤ b (K - 1) * (1 / Real.sin (δ / 2)) + b M * (1 / Real.sin (δ / 2)) +
        (b M - b (K - 1)) * (1 / Real.sin (δ / 2)) :=
      add_le_add (add_le_add hterm1 hterm2) (le_refl _)
    _ = 2 * b M * (1 / Real.sin (δ / 2)) := by ring
    _ ≤ 2 * (1 + (M : ℝ) * δ)⁻¹ * (1 / Real.sin (δ / 2)) := by
        have hbx : b M ≤ (1 + (M : ℝ) * δ)⁻¹ := by
          change (1 + (M : ℝ) * x)⁻¹ ≤ (1 + (M : ℝ) * δ)⁻¹
          apply (inv_le_inv₀ (by positivity) hMδ).mpr
          have h1 : (M : ℝ) * δ ≤ (M : ℝ) * x := mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg M)
          linarith
        have hpos : 0 < 1 + (M : ℝ) * x := by
          have h1 : (M : ℝ) * δ ≤ (M : ℝ) * x := mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg M)
          linarith
        have hbx' : b M ≤ (1 + (M : ℝ) * δ)⁻¹ := hbx
        nlinarith

/-- 5-1：在 $[0, \pi/2]$ 上不一致收敛。 -/
theorem p5_1 : p5_1_stmt := by
  rintro ⟨S, hS⟩
  have hc := hS.uniformCauchySeqOn
  rw [Metric.uniformCauchySeqOn_iff] at hc
  obtain ⟨N, hN⟩ := hc 1 (by norm_num : (0 : ℝ) < 1)
  let M : ℕ := max (max N 10) 1
  have hM10 : 10 ≤ M := le_trans (le_max_right N 10) (le_max_left _ _)
  have hMN : N ≤ M := le_trans (le_max_left N 10) (le_max_left _ _)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set x₀ : ℝ := Real.pi / (4 * M) with hx0_def
  have hx0_mem : x₀ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
    have hpi := Real.pi_pos
    constructor
    · rw [hx0_def]
      positivity
    · rw [hx0_def]
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)).mpr
      nlinarith [Real.pi_pos]
  have hdist := hN (2 * M) (by omega) M hMN x₀ hx0_mem
  have hsum_le : ∀ n ∈ Finset.Ico M (2 * M), (1 / 6 : ℝ) ≤ f n x₀ := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    have hnR : (M : ℝ) ≤ n := by exact_mod_cast hn1
    have hnR2 : (n : ℝ) < 2 * M := by exact_mod_cast hn2
    have hM4 : (4 : ℝ) ≤ 4 * M := by nlinarith [show (1:ℝ) ≤ M by exact_mod_cast (by omega : 1 ≤ M)]
    have harg_lo : Real.pi / 6 ≤ (n : ℝ) * x₀ := by
      have hx_eq : (n : ℝ) * x₀ = ((n : ℝ) / M) * (Real.pi / 4) := by
        rw [hx0_def]
        field_simp
      rw [hx_eq]
      have hratio : 1 ≤ (n : ℝ) / M := (one_le_div hMpos).mpr hnR
      have hp : 0 < Real.pi / 4 := by positivity
      nlinarith [Real.pi_gt_three]
    have harg_hi : (n : ℝ) * x₀ ≤ Real.pi / 2 := by
      rw [hx0_def]
      have hx_eq : (n : ℝ) * (Real.pi / (4 * M)) ≤ (2 * M) * (Real.pi / (4 * M)) := by
        apply mul_le_mul_of_nonneg_right (le_of_lt hnR2) (by positivity)
      calc (n : ℝ) * (Real.pi / (4 * M)) ≤ (2 * M) * (Real.pi / (4 * M)) := hx_eq
        _ = Real.pi / 2 := by field_simp; ring
    have hsin : (1 / 2 : ℝ) ≤ Real.sin ((n : ℝ) * x₀) := by
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two
        (x := Real.pi / 6) (y := (n : ℝ) * x₀) (by linarith [Real.pi_pos]) harg_hi harg_lo
      rwa [Real.sin_pi_div_six] at h
    have hden_lo : (1 : ℝ) < 1 + (n : ℝ) * x₀ := by
      have hx0pos : 0 < x₀ := by rw [hx0_def]; positivity
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have : 0 < (n : ℝ) * x₀ := mul_pos hnpos hx0pos
      linarith
    have hden_hi : 1 + (n : ℝ) * x₀ ≤ 3 := by
      rw [hx0_def]
      have hx_eq : (n : ℝ) * (Real.pi / (4 * M)) ≤ (2 * M) * (Real.pi / (4 * M)) := by
        apply mul_le_mul_of_nonneg_right (le_of_lt hnR2) (by positivity)
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hcalc : (2 * (M : ℝ)) * (Real.pi / (4 * M)) = Real.pi / 2 := by field_simp; ring
      nlinarith [Real.pi_pos]
    rw [f]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hsumIco : (1 / 6 : ℝ) * M ≤ ∑ n ∈ Finset.Ico M (2 * M), f n x₀ := by
    calc (1 / 6 : ℝ) * M = ∑ _n ∈ Finset.Ico M (2 * M), (1 / 6 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico]
          have h2M : 2 * M - M = M := by omega
          rw [h2M]
          ring
      _ ≤ ∑ n ∈ Finset.Ico M (2 * M), f n x₀ := Finset.sum_le_sum hsum_le
  have hdiff_eq : partialSum (2 * M) x₀ - partialSum M x₀ = ∑ n ∈ Finset.Ico M (2 * M), f n x₀ := by
    unfold partialSum
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : M ≤ 2 * M)]
    ring
  rw [Real.dist_eq, abs_lt] at hdist
  have hMre : (10 : ℝ) ≤ M := by exact_mod_cast hM10
  rw [hdiff_eq] at hdist
  linarith [hdist.2]

/-- 5-2：在 $[\delta, \pi/2]$ 上一致收敛。 -/
theorem p5_2 : p5_2_stmt := by
  intro δ hδ
  obtain ⟨hδ0, hδpi⟩ := hδ
  -- 构造一致柯西
  have huc : UniformCauchySeqOn partialSum Filter.atTop (Set.Icc δ (Real.pi / 2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hTend : Filter.Tendsto (fun M : ℕ => 2 * (1 + (M : ℝ) * δ)⁻¹ * (1 / Real.sin (δ / 2)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun M : ℕ => (M : ℝ) * δ) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hδ0 tendsto_natCast_atTop_atTop
      have h2 := Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) h1
      have h3 := h2.inv_tendsto_atTop
      have h4 := h3.const_mul (2 * (1 / Real.sin (δ / 2)))
      rw [mul_zero] at h4
      apply Filter.Tendsto.congr _ h4
      intro M
      dsimp
      ring
    obtain ⟨N₀, hN₀⟩ := (hTend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max N₀ 1, ?_⟩
    intro m hm n hn x hx
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]
      exact lt_of_le_of_lt (tail_dist_le hδ0 hδpi hx (by omega) hmn) (hN₀ m (by omega))
    · exact lt_of_le_of_lt (tail_dist_le hδ0 hδpi hx (by omega) hnm) (hN₀ n (by omega))
  -- 逐点收敛到极限函数 S（在集合外取 0）
  let S : ℝ → ℝ := fun x => if hx : x ∈ Set.Icc δ (Real.pi / 2) then
    Classical.choose (cauchySeq_tendsto_of_complete (huc.cauchySeq hx)) else 0
  have hS : ∀ x ∈ Set.Icc δ (Real.pi / 2),
      Filter.Tendsto (fun n => partialSum n x) Filter.atTop (nhds (S x)) := by
    intro x hx
    simp only [S, dite_eq_left hx]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (huc.cauchySeq hx))
  exact ⟨S, huc.tendstoUniformlyOn_of_tendsto hS⟩

end

end awesome_exams.ma203a.final.y2022_fall_a.p5

module

public import awesome_exams.ma111.final.y2024_spring.p2.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma111.final.y2024_spring.p2

open Filter
open scoped Topology
open scoped Matrix

public section

/-!
# 2024 春 高等代数 II 期末 第 2 题：解答

本文件依次证明：
- `p2_1`：开矩形上 `cos x * cos y` 的全部局部极值点与极值；
- `p2_2`：所有实 `2 × 2` 正交矩阵上 `trace (A ^ 2)` 的全局最值与最值点。
-/

-- ===== 第 2-1 题 =====


private def S21 : Set (ℝ × ℝ) :=
  {q | -(1 / 100 : ℝ) < q.1 ∧ q.1 < 2 * Real.pi ∧
    -(1 / 100 : ℝ) < q.2 ∧ q.2 < 2 * Real.pi}

private noncomputable def F21 (q : ℝ × ℝ) : ℝ :=
  Real.cos q.1 * Real.cos q.2

private lemma isOpen_S21 : IsOpen S21 := by
  have h1 : IsOpen {q : ℝ × ℝ | -(1 / 100 : ℝ) < q.1} :=
    isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {q : ℝ × ℝ | q.1 < 2 * Real.pi} :=
    isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {q : ℝ × ℝ | -(1 / 100 : ℝ) < q.2} :=
    isOpen_lt continuous_const continuous_snd
  have h4 : IsOpen {q : ℝ × ℝ | q.2 < 2 * Real.pi} :=
    isOpen_lt continuous_snd continuous_const
  simpa [S21, Set.ofPred_and, Set.inter_assoc] using h1.inter (h2.inter (h3.inter h4))

private lemma isLocalMax_f21_iff (p : X21) :
    IsLocalMax f21 p ↔ IsLocalMax F21 p.1 := by
  have hS : IsOpen S21 := isOpen_S21
  have hmem : p.1 ∈ S21 := p.2
  have hnhds : 𝓝 p = Filter.comap (Subtype.val : X21 → ℝ × ℝ) (𝓝 p.1) := by
    rw [nhds_induced]
  simp only [IsLocalMax, IsMaxFilter, hnhds, Filter.eventually_comap]
  constructor
  · intro h
    filter_upwards [h, hS.mem_nhds hmem] with b hb hbS
    have := hb (⟨b, hbS⟩ : X21) rfl
    exact this
  · intro h
    filter_upwards [h] with b hb a ha
    have h1 : f21 a = F21 b := by
      rw [show f21 a = F21 a.1 from rfl, show a.1 = b from ha]
    have h2 : f21 p = F21 p.1 := rfl
    rw [h1, h2]
    exact hb

private lemma isLocalMin_f21_iff (p : X21) :
    IsLocalMin f21 p ↔ IsLocalMin F21 p.1 := by
  have hS : IsOpen S21 := isOpen_S21
  have hmem : p.1 ∈ S21 := p.2
  have hnhds : 𝓝 p = Filter.comap (Subtype.val : X21 → ℝ × ℝ) (𝓝 p.1) := by
    rw [nhds_induced]
  simp only [IsLocalMin, IsMinFilter, hnhds, Filter.eventually_comap]
  constructor
  · intro h
    filter_upwards [h, hS.mem_nhds hmem] with b hb hbS
    have := hb (⟨b, hbS⟩ : X21) rfl
    exact this
  · intro h
    filter_upwards [h] with b hb a ha
    have h1 : f21 a = F21 b := by
      rw [show f21 a = F21 a.1 from rfl, show a.1 = b from ha]
    have h2 : f21 p = F21 p.1 := rfl
    rw [h1, h2]
    exact hb

private lemma localExtr_critical {x y : ℝ} (h : IsLocalExtr F21 (x, y)) :
    Real.sin x * Real.cos y = 0 ∧ Real.cos x * Real.sin y = 0 := by
  have hcont1 : Continuous (fun u : ℝ => (u, y)) :=
    continuous_id.prodMk continuous_const
  have hx : IsLocalExtr (fun u : ℝ => F21 (u, y)) x :=
    h.comp_continuous (g := fun u : ℝ => (u, y)) hcont1.continuousAt
  have hd1 : HasDerivAt (fun u : ℝ => F21 (u, y)) (-Real.sin x * Real.cos y) x := by
    have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
    have := hcos.mul_const (Real.cos y)
    simpa [F21] using this
  have hzero1 : -Real.sin x * Real.cos y = 0 := by
    have h0 := hx.deriv_eq_zero
    rwa [hd1.deriv] at h0
  have h1 : Real.sin x * Real.cos y = 0 := by
    simpa using hzero1
  have hcont2 : Continuous (fun v : ℝ => (x, v)) :=
    continuous_const.prodMk continuous_id
  have hy : IsLocalExtr (fun v : ℝ => F21 (x, v)) y :=
    h.comp_continuous (g := fun v : ℝ => (x, v)) hcont2.continuousAt
  have hd2 : HasDerivAt (fun v : ℝ => F21 (x, v)) (Real.cos x * -Real.sin y) y := by
    have hcos : HasDerivAt Real.cos (-Real.sin y) y := Real.hasDerivAt_cos y
    have := hcos.const_mul (Real.cos x)
    simpa [F21] using this
  have hzero2 : Real.cos x * -Real.sin y = 0 := by
    have h0 := hy.deriv_eq_zero
    rwa [hd2.deriv] at h0
  have h2 : Real.cos x * Real.sin y = 0 := by
    simpa using hzero2
  exact ⟨h1, h2⟩

private lemma localMax_critical {x y : ℝ} (h : IsLocalMax F21 (x, y)) :
    Real.sin x * Real.cos y = 0 ∧ Real.cos x * Real.sin y = 0 :=
  localExtr_critical h.isExtrFilter

private lemma localMin_critical {x y : ℝ} (h : IsLocalMin F21 (x, y)) :
    Real.sin x * Real.cos y = 0 ∧ Real.cos x * Real.sin y = 0 :=
  localExtr_critical h.isExtrFilter

private lemma sin_zero_bounds {x : ℝ} (hx0 : -(1 / 100 : ℝ) < x) (hx1 : x < 2 * Real.pi)
    (h : Real.sin x = 0) : x = 0 ∨ x = Real.pi := by
  obtain ⟨k, rfl⟩ := Real.sin_eq_zero_iff.mp h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hklt : k < 2 := by
    by_contra hk
    have hkge : 2 ≤ k := by omega
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkge
    have h2 : (2 : ℝ) * Real.pi ≤ (k : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right hk' hpi.le
    linarith
  have hkgt : -1 < k := by
    by_contra hk
    have hkle : k ≤ -1 := by omega
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hkle
    have h2 : (k : ℝ) * Real.pi ≤ (-1 : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right hk' hpi.le
    have h3 : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl <;> simp

private lemma cos_zero_bounds {x : ℝ} (hx0 : -(1 / 100 : ℝ) < x) (hx1 : x < 2 * Real.pi)
    (h : Real.cos x = 0) : x = Real.pi / 2 ∨ x = 3 * Real.pi / 2 := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
  rw [hk] at hx0 hx1 ⊢
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : 0 ≤ k := by
    by_contra hkneg
    have hkle : k ≤ -1 := by omega
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hkle
    have h2 : (2 * (k : ℝ) + 1) * Real.pi / 2 ≤ -Real.pi / 2 := by nlinarith
    have h3 : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hk1 : k ≤ 1 := by
    by_contra hkge
    have hkge' : 2 ≤ k := by omega
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkge'
    have h2 : 5 * Real.pi / 2 ≤ (2 * (k : ℝ) + 1) * Real.pi / 2 := by nlinarith
    nlinarith
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl <;> norm_num at hk ⊢

private lemma candidate_of_critical {x y : ℝ}
    (hx0 : -(1 / 100 : ℝ) < x) (hx1 : x < 2 * Real.pi)
    (hy0 : -(1 / 100 : ℝ) < y) (hy1 : y < 2 * Real.pi)
    (h1 : Real.sin x * Real.cos y = 0) (h2 : Real.cos x * Real.sin y = 0) :
    ((x = 0 ∨ x = Real.pi) ∧ (y = 0 ∨ y = Real.pi)) ∨
    ((x = Real.pi / 2 ∨ x = 3 * Real.pi / 2) ∧
      (y = Real.pi / 2 ∨ y = 3 * Real.pi / 2)) := by
  rcases mul_eq_zero.mp h1 with h1a | h1b
  · have hcx : Real.cos x ≠ 0 := by
      intro hcx0
      have := Real.sin_sq_add_cos_sq x
      rw [h1a, hcx0] at this
      norm_num at this
    have hy : Real.sin y = 0 := by
      rcases mul_eq_zero.mp h2 with h2a | h2b
      · exact absurd h2a hcx
      · exact h2b
    exact Or.inl ⟨sin_zero_bounds hx0 hx1 h1a, sin_zero_bounds hy0 hy1 hy⟩
  · have hsy : Real.sin y ≠ 0 := by
      intro hsy0
      have := Real.sin_sq_add_cos_sq y
      rw [h1b, hsy0] at this
      norm_num at this
    have hx : Real.cos x = 0 := by
      rcases mul_eq_zero.mp h2 with h2a | h2b
      · exact h2a
      · exact absurd h2b hsy
    exact Or.inr ⟨cos_zero_bounds hx0 hx1 hx, cos_zero_bounds hy0 hy1 h1b⟩


private lemma abs_F21_le_one (q : ℝ × ℝ) : |F21 q| ≤ 1 := by
  have hx : |Real.cos q.1| ≤ 1 := Real.abs_cos_le_one q.1
  have hy : |Real.cos q.2| ≤ 1 := Real.abs_cos_le_one q.2
  have hx0 : 0 ≤ |Real.cos q.1| := abs_nonneg _
  have hy0 : 0 ≤ |Real.cos q.2| := abs_nonneg _
  rw [F21, abs_mul]
  nlinarith

private lemma F21_le_one (q : ℝ × ℝ) : F21 q ≤ 1 :=
  (le_abs_self (F21 q)).trans (abs_F21_le_one q)

private lemma neg_one_le_F21 (q : ℝ × ℝ) : -1 ≤ F21 q := by
  have h := abs_F21_le_one q
  have h2 := neg_abs_le (F21 q)
  linarith

private noncomputable abbrev p00 : X21 :=
  ⟨(0, 0), by norm_num, by nlinarith [Real.pi_pos], by norm_num, by nlinarith [Real.pi_pos]⟩

private noncomputable abbrev p0pi : X21 :=
  ⟨(0, Real.pi), by norm_num, by nlinarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩

private noncomputable abbrev ppi0 : X21 :=
  ⟨(Real.pi, 0), by linarith [Real.pi_pos], by linarith [Real.pi_pos], by norm_num,
    by nlinarith [Real.pi_pos]⟩

private noncomputable abbrev ppipi : X21 :=
  ⟨(Real.pi, Real.pi), by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private noncomputable abbrev phh : X21 :=
  ⟨(Real.pi / 2, Real.pi / 2), by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private noncomputable abbrev pht : X21 :=
  ⟨(Real.pi / 2, 3 * Real.pi / 2), by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private noncomputable abbrev pth : X21 :=
  ⟨(3 * Real.pi / 2, Real.pi / 2), by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private noncomputable abbrev ptt : X21 :=
  ⟨(3 * Real.pi / 2, 3 * Real.pi / 2), by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma f21_p00 : f21 p00 = 1 := by simp [f21, Real.cos_zero]
private lemma f21_p0pi : f21 p0pi = -1 := by simp [f21, Real.cos_zero, Real.cos_pi]
private lemma f21_ppi0 : f21 ppi0 = -1 := by simp [f21, Real.cos_zero, Real.cos_pi]
private lemma f21_ppipi : f21 ppipi = 1 := by simp [f21, Real.cos_pi]

private lemma event_0_1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := by
  have h : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h] with t ht
  simpa only [Set.mem_Ioo] using ht

private lemma sin_pos_of_Ioo {t : ℝ} (ht : 0 < t ∧ t < 1) : 0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_gt_three, ht.2])

private lemma cos_sq_lt_one_of_Ioo {t : ℝ} (ht : 0 < t ∧ t < 1) : Real.cos t ^ 2 < 1 := by
  have hc1 : Real.cos t < 1 := by
    have hle : t ≤ Real.pi := by linarith [Real.pi_gt_three, ht.2]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hle ht.1
    simpa using this
  have hc0 : 0 < Real.cos t := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [Real.pi_gt_three]
    · linarith [Real.pi_gt_three, ht.2]
  nlinarith

private lemma cos_add_pi_div_two_eq (t : ℝ) : Real.cos (Real.pi / 2 + t) = -Real.sin t := by
  rw [add_comm, Real.cos_add_pi_div_two]

private lemma cos_sub_pi_div_two_eq (t : ℝ) : Real.cos (Real.pi / 2 - t) = Real.sin t := by
  rw [show Real.pi / 2 - t = -(t - Real.pi / 2) by ring, Real.cos_neg, Real.cos_sub_pi_div_two]

private lemma cos_three_add_pi_div_two_eq (t : ℝ) :
    Real.cos (3 * Real.pi / 2 + t) = Real.sin t := by
  rw [show 3 * Real.pi / 2 + t = (t + Real.pi / 2) + Real.pi by ring, Real.cos_add_pi,
    Real.cos_add_pi_div_two]
  ring

private lemma cos_three_sub_pi_div_two_eq (t : ℝ) :
    Real.cos (3 * Real.pi / 2 - t) = -Real.sin t := by
  rw [show 3 * Real.pi / 2 - t = (Real.pi / 2 - t) + Real.pi by ring, Real.cos_add_pi,
    cos_sub_pi_div_two_eq]

private lemma tendsto_add_add (a b : ℝ) :
    Tendsto (fun t : ℝ => (a + t, b + t)) (𝓝[>] (0 : ℝ)) (𝓝 (a, b)) := by
  have hcont : Continuous (fun t : ℝ => (a + t, b + t)) := by fun_prop
  have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using h

private lemma tendsto_add_sub (a b : ℝ) :
    Tendsto (fun t : ℝ => (a + t, b - t)) (𝓝[>] (0 : ℝ)) (𝓝 (a, b)) := by
  have hcont : Continuous (fun t : ℝ => (a + t, b - t)) := by fun_prop
  have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using h

private lemma not_isLocalMax_of_curve {f : ℝ × ℝ → ℝ} {a : ℝ × ℝ} {g : ℝ → ℝ × ℝ}
    (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 a))
    (hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), f a < f (g t)) :
    ¬ IsLocalMax f a := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  intro h
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (g t) ≤ f a := hg.eventually h
  obtain ⟨t, h1, h2⟩ := (hle.and hgt).exists
  linarith

private lemma not_isLocalMin_of_curve {f : ℝ × ℝ → ℝ} {a : ℝ × ℝ} {g : ℝ → ℝ × ℝ}
    (hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 a))
    (hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (g t) < f a) :
    ¬ IsLocalMin f a := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  intro h
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f a ≤ f (g t) := hg.eventually h
  obtain ⟨t, h1, h2⟩ := (hle.and hlt).exists
  linarith


private lemma p00_isLocalMax : IsLocalMax f21 p00 := by
  rw [isLocalMax_f21_iff]
  change IsLocalMax F21 ((0 : ℝ), 0)
  simp only [IsLocalMax, IsMaxFilter]
  rw [show F21 ((0 : ℝ), 0) = 1 by norm_num [F21]]
  filter_upwards with q
  exact F21_le_one q

private lemma p00_not_isLocalMin : ¬ IsLocalMin f21 p00 := by
  rw [isLocalMin_f21_iff]
  change ¬ IsLocalMin F21 ((0 : ℝ), 0)
  apply not_isLocalMin_of_curve (g := fun t : ℝ => (0 + t, 0 + t)) (tendsto_add_add 0 0)
  have hval : F21 ((0 : ℝ), 0) = 1 := by norm_num [F21]
  filter_upwards [event_0_1] with t ht
  have hcos := cos_sq_lt_one_of_Ioo ht
  have hg : F21 (0 + t, 0 + t) = Real.cos t ^ 2 := by
    rw [F21, zero_add]
    ring
  rw [hval, hg]
  exact hcos

private lemma phh_not_isLocalMax : ¬ IsLocalMax f21 phh := by
  rw [isLocalMax_f21_iff]
  change ¬ IsLocalMax F21 (Real.pi / 2, Real.pi / 2)
  apply not_isLocalMax_of_curve (g := fun t : ℝ => (Real.pi / 2 + t, Real.pi / 2 + t))
    (tendsto_add_add _ _)
  have hval : F21 (Real.pi / 2, Real.pi / 2) = 0 := by
    simp [F21, Real.cos_pi_div_two]
  filter_upwards [event_0_1] with t ht
  have hs := sin_pos_of_Ioo ht
  have hg : F21 (Real.pi / 2 + t, Real.pi / 2 + t) = Real.sin t ^ 2 := by
    rw [F21, cos_add_pi_div_two_eq]
    ring
  rw [hval, hg]
  exact pow_pos hs 2

private lemma phh_not_isLocalMin : ¬ IsLocalMin f21 phh := by
  rw [isLocalMin_f21_iff]
  change ¬ IsLocalMin F21 (Real.pi / 2, Real.pi / 2)
  apply not_isLocalMin_of_curve (g := fun t : ℝ => (Real.pi / 2 + t, Real.pi / 2 - t))
    (tendsto_add_sub _ _)
  have hval : F21 (Real.pi / 2, Real.pi / 2) = 0 := by
    simp [F21, Real.cos_pi_div_two]
  filter_upwards [event_0_1] with t ht
  have hs := sin_pos_of_Ioo ht
  have hg : F21 (Real.pi / 2 + t, Real.pi / 2 - t) = -Real.sin t ^ 2 := by
    rw [F21, cos_add_pi_div_two_eq, cos_sub_pi_div_two_eq]
    ring
  rw [hval, hg]
  nlinarith [pow_pos hs 2]


private lemma cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  have h := cos_three_add_pi_div_two_eq 0
  simpa using h

private lemma ppipi_isLocalMax : IsLocalMax f21 ppipi := by
  rw [isLocalMax_f21_iff]
  change IsLocalMax F21 (Real.pi, Real.pi)
  simp only [IsLocalMax, IsMaxFilter]
  rw [show F21 (Real.pi, Real.pi) = 1 by simp [F21, Real.cos_pi]]
  filter_upwards with q
  exact F21_le_one q

private lemma p0pi_isLocalMin : IsLocalMin f21 p0pi := by
  rw [isLocalMin_f21_iff]
  change IsLocalMin F21 ((0 : ℝ), Real.pi)
  simp only [IsLocalMin, IsMinFilter]
  rw [show F21 ((0 : ℝ), Real.pi) = -1 by simp [F21, Real.cos_zero, Real.cos_pi]]
  filter_upwards with q
  exact neg_one_le_F21 q

private lemma ppi0_isLocalMin : IsLocalMin f21 ppi0 := by
  rw [isLocalMin_f21_iff]
  change IsLocalMin F21 (Real.pi, (0 : ℝ))
  simp only [IsLocalMin, IsMinFilter]
  rw [show F21 (Real.pi, (0 : ℝ)) = -1 by simp [F21, Real.cos_zero, Real.cos_pi]]
  filter_upwards with q
  exact neg_one_le_F21 q

private lemma ppipi_not_isLocalMin : ¬ IsLocalMin f21 ppipi := by
  rw [isLocalMin_f21_iff]
  change ¬ IsLocalMin F21 (Real.pi, Real.pi)
  apply not_isLocalMin_of_curve (g := fun t : ℝ => (Real.pi + t, Real.pi + t))
    (tendsto_add_add _ _)
  have hval : F21 (Real.pi, Real.pi) = 1 := by simp [F21, Real.cos_pi]
  filter_upwards [event_0_1] with t ht
  have hcos := cos_sq_lt_one_of_Ioo ht
  have hg : F21 (Real.pi + t, Real.pi + t) = Real.cos t ^ 2 := by
    rw [F21, show Real.pi + t = t + Real.pi by ring, Real.cos_add_pi]
    ring
  rw [hval, hg]
  exact hcos

private lemma p0pi_not_isLocalMax : ¬ IsLocalMax f21 p0pi := by
  rw [isLocalMax_f21_iff]
  change ¬ IsLocalMax F21 ((0 : ℝ), Real.pi)
  apply not_isLocalMax_of_curve (g := fun t : ℝ => (0 + t, Real.pi + t))
    (tendsto_add_add 0 _)
  have hval : F21 ((0 : ℝ), Real.pi) = -1 := by simp [F21, Real.cos_zero, Real.cos_pi]
  filter_upwards [event_0_1] with t ht
  have hcos := cos_sq_lt_one_of_Ioo ht
  have hg : F21 (0 + t, Real.pi + t) = -Real.cos t ^ 2 := by
    rw [F21, zero_add, show Real.pi + t = t + Real.pi by ring, Real.cos_add_pi]
    ring
  rw [hval, hg]
  nlinarith

private lemma ppi0_not_isLocalMax : ¬ IsLocalMax f21 ppi0 := by
  rw [isLocalMax_f21_iff]
  change ¬ IsLocalMax F21 (Real.pi, (0 : ℝ))
  apply not_isLocalMax_of_curve (g := fun t : ℝ => (Real.pi + t, 0 + t))
    (tendsto_add_add _ 0)
  have hval : F21 (Real.pi, (0 : ℝ)) = -1 := by simp [F21, Real.cos_zero, Real.cos_pi]
  filter_upwards [event_0_1] with t ht
  have hcos := cos_sq_lt_one_of_Ioo ht
  have hg : F21 (Real.pi + t, 0 + t) = -Real.cos t ^ 2 := by
    rw [F21, zero_add, show Real.pi + t = t + Real.pi by ring, Real.cos_add_pi]
    ring
  rw [hval, hg]
  nlinarith

private lemma pht_not_isLocalMax : ¬ IsLocalMax f21 pht := by
  rw [isLocalMax_f21_iff]
  change ¬ IsLocalMax F21 (Real.pi / 2, 3 * Real.pi / 2)
  apply not_isLocalMax_of_curve (g := fun t : ℝ => (Real.pi / 2 + t, 3 * Real.pi / 2 - t))
    (tendsto_add_sub _ _)
  have hval : F21 (Real.pi / 2, 3 * Real.pi / 2) = 0 := by
    simp [F21, Real.cos_pi_div_two, cos_three_pi_div_two]
  filter_upwards [event_0_1] with t ht
  have hs := sin_pos_of_Ioo ht
  have hg : F21 (Real.pi / 2 + t, 3 * Real.pi / 2 - t) = Real.sin t ^ 2 := by
    rw [F21, cos_add_pi_div_two_eq, cos_three_sub_pi_div_two_eq]
    ring
  rw [hval, hg]
  exact pow_pos hs 2

private lemma pht_not_isLocalMin : ¬ IsLocalMin f21 pht := by
  rw [isLocalMin_f21_iff]
  change ¬ IsLocalMin F21 (Real.pi / 2, 3 * Real.pi / 2)
  apply not_isLocalMin_of_curve (g := fun t : ℝ => (Real.pi / 2 + t, 3 * Real.pi / 2 + t))
    (tendsto_add_add _ _)
  have hval : F21 (Real.pi / 2, 3 * Real.pi / 2) = 0 := by
    simp [F21, Real.cos_pi_div_two, cos_three_pi_div_two]
  filter_upwards [event_0_1] with t ht
  have hs := sin_pos_of_Ioo ht
  have hg : F21 (Real.pi / 2 + t, 3 * Real.pi / 2 + t) = -Real.sin t ^ 2 := by
    rw [F21, cos_add_pi_div_two_eq, cos_three_add_pi_div_two_eq]
    ring
  rw [hval, hg]
  nlinarith [pow_pos hs 2]

private lemma pth_not_isLocalMax : ¬ IsLocalMax f21 pth := by
  rw [isLocalMax_f21_iff]
  change ¬ IsLocalMax F21 (3 * Real.pi / 2, Real.pi / 2)
  apply not_isLocalMax_of_curve (g := fun t : ℝ => (3 * Real.pi / 2 + t, Real.pi / 2 - t))
    (tendsto_add_sub _ _)
  have hval : F21 (3 * Real.pi / 2, Real.pi / 2) = 0 := by
    simp [F21, Real.cos_pi_div_two, cos_three_pi_div_two]
  filter_upwards [event_0_1] with t ht
  have hs := sin_pos_of_Ioo ht
  have hg : F21 (3 * Real.pi / 2 + t, Real.pi / 2 - t) = Real.sin t ^ 2 := by
    rw [F21, cos_three_add_pi_div_two_eq, cos_sub_pi_div_two_eq]
    ring
  rw [hval, hg]
  exact pow_pos hs 2

private lemma pth_not_isLocalMin : ¬ IsLocalMin f21 pth := by
  rw [isLocalMin_f21_iff]
  change ¬ IsLocalMin F21 (3 * Real.pi / 2, Real.pi / 2)
  apply not_isLocalMin_of_curve (g := fun t : ℝ => (3 * Real.pi / 2 + t, Real.pi / 2 + t))
    (tendsto_add_add _ _)
  have hval : F21 (3 * Real.pi / 2, Real.pi / 2) = 0 := by
    simp [F21, Real.cos_pi_div_two, cos_three_pi_div_two]
  filter_upwards [event_0_1] with t ht
  have hs := sin_pos_of_Ioo ht
  have hg : F21 (3 * Real.pi / 2 + t, Real.pi / 2 + t) = -Real.sin t ^ 2 := by
    rw [F21, cos_three_add_pi_div_two_eq, cos_add_pi_div_two_eq]
    ring
  rw [hval, hg]
  nlinarith [pow_pos hs 2]

private lemma ptt_not_isLocalMax : ¬ IsLocalMax f21 ptt := by
  rw [isLocalMax_f21_iff]
  change ¬ IsLocalMax F21 (3 * Real.pi / 2, 3 * Real.pi / 2)
  apply not_isLocalMax_of_curve (g := fun t : ℝ => (3 * Real.pi / 2 + t, 3 * Real.pi / 2 + t))
    (tendsto_add_add _ _)
  have hval : F21 (3 * Real.pi / 2, 3 * Real.pi / 2) = 0 := by
    simp [F21, cos_three_pi_div_two]
  filter_upwards [event_0_1] with t ht
  have hs := sin_pos_of_Ioo ht
  have hg : F21 (3 * Real.pi / 2 + t, 3 * Real.pi / 2 + t) = Real.sin t ^ 2 := by
    rw [F21, cos_three_add_pi_div_two_eq]
    ring
  rw [hval, hg]
  exact pow_pos hs 2

private lemma ptt_not_isLocalMin : ¬ IsLocalMin f21 ptt := by
  rw [isLocalMin_f21_iff]
  change ¬ IsLocalMin F21 (3 * Real.pi / 2, 3 * Real.pi / 2)
  apply not_isLocalMin_of_curve (g := fun t : ℝ => (3 * Real.pi / 2 + t, 3 * Real.pi / 2 - t))
    (tendsto_add_sub _ _)
  have hval : F21 (3 * Real.pi / 2, 3 * Real.pi / 2) = 0 := by
    simp [F21, cos_three_pi_div_two]
  filter_upwards [event_0_1] with t ht
  have hs := sin_pos_of_Ioo ht
  have hg : F21 (3 * Real.pi / 2 + t, 3 * Real.pi / 2 - t) = -Real.sin t ^ 2 := by
    rw [F21, cos_three_add_pi_div_two_eq, cos_three_sub_pi_div_two_eq]
    ring
  rw [hval, hg]
  nlinarith [pow_pos hs 2]


theorem p2_1 : p2_1_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    constructor
    · intro hmax
      have hcrit := localMax_critical ((isLocalMax_f21_iff p).mp hmax)
      rcases candidate_of_critical p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hcrit.1 hcrit.2 with
        ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rcases hx with hx0 | hxpi <;> rcases hy with hy0 | hypi
        · left
          exact Prod.ext hx0 hy0
        · exfalso
          have hp : p = p0pi := Subtype.ext (Prod.ext hx0 hypi)
          rw [hp] at hmax
          exact p0pi_not_isLocalMax hmax
        · exfalso
          have hp : p = ppi0 := Subtype.ext (Prod.ext hxpi hy0)
          rw [hp] at hmax
          exact ppi0_not_isLocalMax hmax
        · right
          exact Prod.ext hxpi hypi
      · rcases hx with hx2 | hx3 <;> rcases hy with hy2 | hy3
        · exfalso
          have hp : p = phh := Subtype.ext (Prod.ext hx2 hy2)
          rw [hp] at hmax
          exact phh_not_isLocalMax hmax
        · exfalso
          have hp : p = pht := Subtype.ext (Prod.ext hx2 hy3)
          rw [hp] at hmax
          exact pht_not_isLocalMax hmax
        · exfalso
          have hp : p = pth := Subtype.ext (Prod.ext hx3 hy2)
          rw [hp] at hmax
          exact pth_not_isLocalMax hmax
        · exfalso
          have hp : p = ptt := Subtype.ext (Prod.ext hx3 hy3)
          rw [hp] at hmax
          exact ptt_not_isLocalMax hmax
    · intro h
      rcases h with h | h
      · have hp : p = p00 := Subtype.ext h
        rw [hp]
        exact p00_isLocalMax
      · have hp : p = ppipi := Subtype.ext h
        rw [hp]
        exact ppipi_isLocalMax
  · intro p
    constructor
    · intro hmin
      have hcrit := localMin_critical ((isLocalMin_f21_iff p).mp hmin)
      rcases candidate_of_critical p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hcrit.1 hcrit.2 with
        ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rcases hx with hx0 | hxpi <;> rcases hy with hy0 | hypi
        · exfalso
          have hp : p = p00 := Subtype.ext (Prod.ext hx0 hy0)
          rw [hp] at hmin
          exact p00_not_isLocalMin hmin
        · left
          exact Prod.ext hx0 hypi
        · right
          exact Prod.ext hxpi hy0
        · exfalso
          have hp : p = ppipi := Subtype.ext (Prod.ext hxpi hypi)
          rw [hp] at hmin
          exact ppipi_not_isLocalMin hmin
      · rcases hx with hx2 | hx3 <;> rcases hy with hy2 | hy3
        · exfalso
          have hp : p = phh := Subtype.ext (Prod.ext hx2 hy2)
          rw [hp] at hmin
          exact phh_not_isLocalMin hmin
        · exfalso
          have hp : p = pht := Subtype.ext (Prod.ext hx2 hy3)
          rw [hp] at hmin
          exact pht_not_isLocalMin hmin
        · exfalso
          have hp : p = pth := Subtype.ext (Prod.ext hx3 hy2)
          rw [hp] at hmin
          exact pth_not_isLocalMin hmin
        · exfalso
          have hp : p = ptt := Subtype.ext (Prod.ext hx3 hy3)
          rw [hp] at hmin
          exact ptt_not_isLocalMin hmin
    · intro h
      rcases h with h | h
      · have hp : p = p0pi := Subtype.ext h
        rw [hp]
        exact p0pi_isLocalMin
      · have hp : p = ppi0 := Subtype.ext h
        rw [hp]
        exact ppi0_isLocalMin
  · intro p h
    rcases h with h | h
    · have hp : p = p00 := Subtype.ext h
      rw [hp]
      exact f21_p00
    · have hp : p = ppipi := Subtype.ext h
      rw [hp]
      exact f21_ppipi
  · intro p h
    rcases h with h | h
    · have hp : p = p0pi := Subtype.ext h
      rw [hp]
      exact f21_p0pi
    · have hp : p = ppi0 := Subtype.ext h
      rw [hp]
      exact f21_ppi0

-- ===== 第 2-2 题 =====


private lemma O2_rel00 (A : O2) :
    A.1 0 0 * A.1 0 0 + A.1 1 0 * A.1 1 0 = 1 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) A.2
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h

private lemma O2_rel11 (A : O2) :
    A.1 0 1 * A.1 0 1 + A.1 1 1 * A.1 1 1 = 1 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) A.2
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h

private lemma O2_rel01 (A : O2) :
    A.1 0 0 * A.1 0 1 + A.1 1 0 * A.1 1 1 = 0 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) A.2
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h

private lemma O2_rel10 (A : O2) :
    A.1 0 1 * A.1 0 0 + A.1 1 1 * A.1 1 0 = 0 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) A.2
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h

private lemma f22_formula (A : O2) :
    f22 A = 2 - (A.1 0 1 - A.1 1 0) ^ 2 := by
  have h00 := O2_rel00 A
  have h11 := O2_rel11 A
  simp only [f22, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [h00, h11]

private lemma det_sq (A : O2) : (A.1.det) ^ 2 = 1 := by
  have h00 := O2_rel00 A
  have h11 := O2_rel11 A
  have h01 := O2_rel01 A
  rw [Matrix.det_fin_two]
  nlinarith [h00, h11, h01]

private lemma trace_det_identity (A : O2) :
    (A.1 0 0 + A.1 1 1) ^ 2 + (A.1 0 1 - A.1 1 0) ^ 2 = 2 + 2 * (A.1.det) := by
  have h00 := O2_rel00 A
  have h11 := O2_rel11 A
  rw [Matrix.det_fin_two]
  nlinarith [h00, h11]


private lemma matrix_eq_of_entries (A : O2) (a b c d : ℝ)
    (ha : A.1 0 0 = a) (hb : A.1 0 1 = b) (hc : A.1 1 0 = c) (hd : A.1 1 1 = d) :
    A.1 = !![a, b; c, d] := by
  simpa [ha, hb, hc, hd] using (Matrix.eta_fin_two A.1)

private lemma neg_one_eq_matrix : (-1 : Matrix (Fin 2) (Fin 2) ℝ) = !![(-1), 0; 0, (-1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma f22_le_two (A : O2) : f22 A ≤ 2 := by
  rw [f22_formula A]
  nlinarith [sq_nonneg (A.1 0 1 - A.1 1 0)]

private lemma neg_two_le_f22 (A : O2) : -2 ≤ f22 A := by
  rw [f22_formula A]
  have h00 := O2_rel00 A
  have h11 := O2_rel11 A
  nlinarith [sq_nonneg (A.1 0 0), sq_nonneg (A.1 1 1), sq_nonneg (A.1 0 1 + A.1 1 0),
    h00, h11]

private lemma f22_eq_two_iff_entries (A : O2) :
    f22 A = 2 ↔ A.1 0 1 = A.1 1 0 := by
  rw [f22_formula A]
  constructor
  · intro h
    have hsq : (A.1 0 1 - A.1 1 0) ^ 2 = 0 := by linarith
    have hsub : A.1 0 1 - A.1 1 0 = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro h
    rw [h]
    ring

private lemma f22_eq_two_iff (A : O2) :
    f22 A = 2 ↔ A.1 = 1 ∨ A.1 = -1 ∨ A.1.det = -1 := by
  rw [f22_eq_two_iff_entries A]
  constructor
  · intro hbc
    have h00 := O2_rel00 A
    have h11 := O2_rel11 A
    have h01 := O2_rel01 A
    rcases eq_or_ne (A.1 0 1) 0 with hb0 | hbne
    · have hb : A.1 0 1 = 0 := hb0
      have hc : A.1 1 0 = 0 := by rw [← hbc]; exact hb0
      have ha2 : (A.1 0 0) ^ 2 = 1 := by nlinarith [h00, hc]
      have hd2 : (A.1 1 1) ^ 2 = 1 := by nlinarith [h11, hb]
      rcases sq_eq_one_iff.mp ha2 with ha | ha <;> rcases sq_eq_one_iff.mp hd2 with hd | hd
      · left
        exact (matrix_eq_of_entries A 1 0 0 1 ha hb hc hd).trans Matrix.one_fin_two.symm
      · right; right
        rw [Matrix.det_fin_two, ha, hb, hc, hd]
        norm_num
      · right; right
        rw [Matrix.det_fin_two, ha, hb, hc, hd]
        norm_num
      · right; left
        exact (matrix_eq_of_entries A (-1) 0 0 (-1) ha hb hc hd).trans neg_one_eq_matrix.symm
    · have h01' := h01
      rw [← hbc] at h01'
      have hfac : A.1 0 1 * (A.1 0 0 + A.1 1 1) = 0 := by nlinarith [h01']
      have hsum : A.1 0 0 + A.1 1 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hbne
      have hd : A.1 1 1 = -A.1 0 0 := by linarith
      rw [← hbc] at h00
      right; right
      rw [Matrix.det_fin_two, hd, ← hbc]
      nlinarith [h00]
  · intro h
    rcases h with h | h | h
    · rw [h]
      simp
    · rw [h]
      simp
    · have hsum : (A.1 0 0 + A.1 1 1) ^ 2 + (A.1 0 1 - A.1 1 0) ^ 2 = 0 := by
        have := trace_det_identity A
        rw [h] at this
        norm_num at this
        exact this
      have hbc_sq : (A.1 0 1 - A.1 1 0) ^ 2 = 0 := by
        linarith [sq_nonneg (A.1 0 0 + A.1 1 1), sq_nonneg (A.1 0 1 - A.1 1 0)]
      have hbcf : A.1 0 1 - A.1 1 0 = 0 := sq_eq_zero_iff.mp hbc_sq
      linarith


private lemma J2_mem_O2 : (J2 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * J2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma J2_eq_matrix : (J2 : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := rfl

private lemma neg_J2_eq_matrix : (-J2 : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2, Matrix.neg_apply]

private lemma one_mem_O2 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by
  simp

private lemma f22_eq_neg_two_iff (A : O2) :
    f22 A = -2 ↔ A.1 = J2 ∨ A.1 = -J2 := by
  rw [f22_formula A]
  constructor
  · intro h
    have hsq : (A.1 0 1 - A.1 1 0) ^ 2 = 4 := by linarith
    have h00 := O2_rel00 A
    have h11 := O2_rel11 A
    have hb2le : A.1 0 1 ^ 2 ≤ 1 := by nlinarith [h11, sq_nonneg (A.1 1 1)]
    have hc2le : A.1 1 0 ^ 2 ≤ 1 := by nlinarith [h00, sq_nonneg (A.1 0 0)]
    have hsum0 : (A.1 0 1 + A.1 1 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (A.1 0 1 + A.1 1 0), hb2le, hc2le, hsq]
    have hbc0 : A.1 0 1 + A.1 1 0 = 0 := sq_eq_zero_iff.mp hsum0
    have hc_eq : A.1 1 0 = -A.1 0 1 := by linarith
    have hb2 : A.1 0 1 ^ 2 = 1 := by nlinarith [hsq, hc_eq]
    rcases sq_eq_one_iff.mp hb2 with hb | hb
    · have hc : A.1 1 0 = -1 := by linarith
      have ha2 : A.1 0 0 ^ 2 = 0 := by nlinarith [h00, hc]
      have ha : A.1 0 0 = 0 := sq_eq_zero_iff.mp ha2
      have hd2 : A.1 1 1 ^ 2 = 0 := by nlinarith [h11, hb]
      have hd : A.1 1 1 = 0 := sq_eq_zero_iff.mp hd2
      right
      exact (matrix_eq_of_entries A 0 1 (-1) 0 ha hb hc hd).trans neg_J2_eq_matrix.symm
    · have hc : A.1 1 0 = 1 := by linarith
      have ha2 : A.1 0 0 ^ 2 = 0 := by nlinarith [h00, hc]
      have ha : A.1 0 0 = 0 := sq_eq_zero_iff.mp ha2
      have hd2 : A.1 1 1 ^ 2 = 0 := by nlinarith [h11, hb]
      have hd : A.1 1 1 = 0 := sq_eq_zero_iff.mp hd2
      left
      exact (matrix_eq_of_entries A 0 (-1) 1 0 ha hb hc hd).trans J2_eq_matrix.symm
  · intro h
    rcases h with h | h
    · rw [h]
      norm_num [J2]
    · rw [h]
      norm_num [J2, Matrix.neg_apply]

theorem p2_2 : p2_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨1, one_mem_O2⟩, (f22_eq_two_iff _).mpr (Or.inl rfl)⟩
  · intro A
    exact f22_le_two A
  · exact ⟨⟨J2, J2_mem_O2⟩, (f22_eq_neg_two_iff _).mpr (Or.inl rfl)⟩
  · intro A
    exact neg_two_le_f22 A
  · intro A
    exact f22_eq_two_iff A
  · intro A
    exact f22_eq_neg_two_iff A

theorem p2 : p2_stmt := ⟨p2_1, p2_2⟩

end

end awesome_exams.ma111.final.y2024_spring.p2

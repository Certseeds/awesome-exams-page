module

public import awesome_exams.ma101a.midterm.y2020_fall.p1_6.statement

import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p1_6

public section

/-!
# 第 1-6 题（判断题，答案“对”）的证明

设 $I \subseteq \mathbb{R}$ 为区间（即 `Convex ℝ I`），$f : \mathbb{R} \to \mathbb{R}$ 在 $I$ 上
连续且单射。要证 $f$ 在 $I$ 上严格递增或严格递减。

证明路线：
- 若 $I$ 中不存在 $a < b$ 的两点，则 `StrictMonoOn f I` 与 `StrictAntiOn f I` 都空洞成立。
- 否则取 $a, b \in I$ 满足 $a < b$；由单射性 $f(a) \ne f(b)$，故或 $f(a) < f(b)$ 或 $f(b) < f(a)$。
- 关键引理：若 $a < b$ 且 $f(a) < f(b)$，则对任意 $x < y$（均属于 $I$），在闭区间
  $[L, U] = [\min(a,x), \max(b,y)] \subseteq I$ 上应用 Mathlib 的
  `ContinuousOn.strictMonoOn_of_injOn_Icc'`：连续单射在闭区间上或严格递增或严格递减。
  由于 $[a,b] \subseteq [L,U]$ 且 $f(a) < f(b)$，严格递减情形不可能，故在 $[L,U]$ 上严格递增，
  从而 $f(x) < f(y)$。于是 $f$ 在 $I$ 上严格递增。$f(b) < f(a)$ 的情形同理得严格递减。
-/

/-- 辅助引理：若连续单射 `f` 在区间 `I` 上存在 `a < b` 使 `f a < f b`，则 `f` 在 `I` 上
严格递增。 -/
private lemma strictMonoOn_of_lt_of_mem {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hf : ContinuousOn f I) (hinj : Set.InjOn f I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hfab : f a < f b) :
    StrictMonoOn f I := by
  intro x hx y hy hxy
  -- 把 `a, b, x, y` 全部放进闭区间 `[L, U] ⊆ I`。
  set L := min a x
  set U := max b y
  have hL : L ∈ I := by
    rcases le_total a x with h | h
    · simpa [L, min_eq_left h] using ha
    · simpa [L, min_eq_right h] using hx
  have hU : U ∈ I := by
    rcases le_total b y with h | h
    · simpa [U, max_eq_right h] using hy
    · simpa [U, max_eq_left h] using hb
  have hLU : L ≤ U := (min_le_left a x).trans (hab.le.trans (le_max_left b y))
  have hsub : Set.Icc L U ⊆ I := hI.ordConnected.out hL hU
  -- 连续单射在闭区间 `[L, U]` 上或严格递增或严格递减。
  have hor : StrictMonoOn f (Set.Icc L U) ∨ StrictAntiOn f (Set.Icc L U) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc' hLU (hf.mono hsub) (hinj.mono hsub)
  have haI : a ∈ Set.Icc L U := ⟨min_le_left a x, hab.le.trans (le_max_left b y)⟩
  have hbI : b ∈ Set.Icc L U := ⟨(min_le_left a x).trans hab.le, le_max_left b y⟩
  -- `f a < f b` 排除严格递减。
  have hnotanti : ¬ StrictAntiOn f (Set.Icc L U) := fun hanti =>
    (not_lt.mpr hfab.le) (hanti haI hbI hab)
  have hmono : StrictMonoOn f (Set.Icc L U) := hor.resolve_right hnotanti
  exact hmono ⟨min_le_right a x, hxy.le.trans (le_max_right b y)⟩
    ⟨(min_le_right a x).trans hxy.le, le_max_right b y⟩ hxy

/-- 辅助引理：若连续单射 `f` 在区间 `I` 上存在 `a < b` 使 `f b < f a`，则 `f` 在 `I` 上
严格递减。 -/
private lemma strictAntiOn_of_lt_of_mem {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hf : ContinuousOn f I) (hinj : Set.InjOn f I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hfba : f b < f a) :
    StrictAntiOn f I := by
  intro x hx y hy hxy
  set L := min a x
  set U := max b y
  have hL : L ∈ I := by
    rcases le_total a x with h | h
    · simpa [L, min_eq_left h] using ha
    · simpa [L, min_eq_right h] using hx
  have hU : U ∈ I := by
    rcases le_total b y with h | h
    · simpa [U, max_eq_right h] using hy
    · simpa [U, max_eq_left h] using hb
  have hLU : L ≤ U := (min_le_left a x).trans (hab.le.trans (le_max_left b y))
  have hsub : Set.Icc L U ⊆ I := hI.ordConnected.out hL hU
  have hor : StrictMonoOn f (Set.Icc L U) ∨ StrictAntiOn f (Set.Icc L U) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc' hLU (hf.mono hsub) (hinj.mono hsub)
  have haI : a ∈ Set.Icc L U := ⟨min_le_left a x, hab.le.trans (le_max_left b y)⟩
  have hbI : b ∈ Set.Icc L U := ⟨(min_le_left a x).trans hab.le, le_max_left b y⟩
  -- `f b < f a` 排除严格递增。
  have hnotmono : ¬ StrictMonoOn f (Set.Icc L U) := fun hmono =>
    (not_lt.mpr hfba.le) (hmono haI hbI hab)
  have hanti : StrictAntiOn f (Set.Icc L U) := hor.resolve_left hnotmono
  exact hanti ⟨min_le_right a x, hxy.le.trans (le_max_right b y)⟩
    ⟨(min_le_right a x).trans hxy.le, le_max_right b y⟩ hxy

/-- 第 1-6 题：区间上连续且单射的函数必严格单调（严格递增或严格递减）。 -/
theorem p1_6 : p1_6_stmt := by
  intro I f hI hf hinj
  by_cases h : ∃ a ∈ I, ∃ b ∈ I, a < b
  · -- 区间含两点 `a < b`；由单射性 `f a ≠ f b`，按二者大小分两种情形。
    obtain ⟨a, ha, b, hb, hab⟩ := h
    have hne : f a ≠ f b := fun hfeq => hab.ne (hinj ha hb hfeq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (strictMonoOn_of_lt_of_mem hI hf hinj ha hb hab hlt)
    · exact Or.inr (strictAntiOn_of_lt_of_mem hI hf hinj ha hb hab hgt)
  · -- 区间至多含一点；严格单调的两种情形都空洞成立。
    refine Or.inl ?_
    intro x hx y hy hxy
    exact absurd ⟨x, hx, y, hy, hxy⟩ h

end

end awesome_exams.ma101a.midterm.y2020_fall.p1_6

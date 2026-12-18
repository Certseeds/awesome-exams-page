module

public import awesome_exams.ma101a.midterm.y2022_fall.p6.statement
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2022_fall.p6

open Filter
open scoped Topology

public section

/-- 第 6-1 题：$\lim_{x\to+\infty}\bigl(b-x\ln(1+a/x)\bigr)=b-a$，取 $L=b-a$ 即得极限存在且有限。 -/
theorem p6_1 : p6_1_stmt := by
  intro a b _ _ _
  refine ⟨b - a, ?_⟩
  have h := (Real.tendsto_mul_log_one_add_div_atTop a).const_sub b
  simpa using h

/-- 第 6-2 题：令 $g(x)=b-x\ln(1+a/x)$。由 $\ln(1+a)<b$ 得 $g(1)>0$；由 6-1 的极限
$g(x)\to b-a<0$ 得某 $T>1$ 使 $g(T)<0$；$g$ 在 $[1,T]$ 上连续，由介值定理得
$t\in(1,T)$ 使 $g(t)=0$，即 $t\ln(1+a/t)=b$。 -/
theorem p6_2 : p6_2_stmt := by
  intro a b ha hlog hba
  -- 记 $g(x)=b-x\ln(1+a/x)$。
  let g : ℝ → ℝ := fun x => b - x * Real.log (1 + a / x)
  -- 由 6-1 的极限 $x\ln(1+a/x)\to a$，得 $g(x)\to b-a<0$。
  have hlim : Tendsto g atTop (𝓝 (b - a)) := by
    have h := (Real.tendsto_mul_log_one_add_div_atTop a).const_sub b
    simpa [g] using h
  have hneg : ∀ᶠ x in atTop, g x < 0 :=
    hlim.eventually (Iio_mem_nhds (by linarith : b - a < 0))
  -- 取大的 $T>1$ 使 $g(T)<0$。
  have hev : ∀ᶠ x in atTop, 1 < x ∧ g x < 0 :=
    (eventually_gt_atTop (1 : ℝ)).and hneg
  obtain ⟨T, hT1, hTneg⟩ := hev.exists
  -- $g(1)=b-\ln(1+a)>0$。
  have hg1 : 0 < g 1 := by
    have h1 : g 1 = b - Real.log (1 + a) := by simp [g]
    linarith
  -- $g$ 在闭区间 $[1,T]$ 上连续：$x\ge1>0$ 时 $1+a/x>0$。
  have hcont : ContinuousOn g (Set.Icc 1 T) := by
    have hpos : ∀ x ∈ Set.Icc (1 : ℝ) T, 0 < x := fun x hx => by linarith [hx.1]
    have hden : ∀ x ∈ Set.Icc (1 : ℝ) T, x ≠ 0 := fun x hx => ne_of_gt (hpos x hx)
    have hlin : ContinuousOn (fun x : ℝ => 1 + a / x) (Set.Icc 1 T) :=
      continuousOn_const.add ((continuousOn_const (c := a)).div continuousOn_id hden)
    have hlogcont : ContinuousOn (fun x : ℝ => Real.log (1 + a / x)) (Set.Icc 1 T) := by
      apply ContinuousOn.log hlin
      intro x hx
      have hx0 : 0 < x := hpos x hx
      have h1 : 0 < a / x := div_pos ha hx0
      linarith
    exact continuousOn_const.sub (continuousOn_id.mul hlogcont)
  -- 介值定理：$0$ 介于 $g(T)<0$ 与 $g(1)>0$ 之间。
  have hmem : (0 : ℝ) ∈ g '' Set.Icc (1 : ℝ) T := by
    apply intermediate_value_Icc' (by linarith : (1 : ℝ) ≤ T) hcont
    exact ⟨le_of_lt hTneg, le_of_lt hg1⟩
  obtain ⟨t, htmem, hgt⟩ := hmem
  rw [Set.mem_Icc] at htmem
  -- 因 $g(t)=0$ 而 $g(1)>0$，故 $t\ne1$；又 $1\le t$，所以 $1<t$。
  have h1t : 1 < t := by
    refine lt_of_le_of_ne htmem.1 ?_
    rintro rfl
    linarith
  refine ⟨t, h1t, ?_⟩
  have hgt' : b - t * Real.log (1 + a / t) = 0 := hgt
  linarith

/-- 第 6 题：`p6_1_stmt ∧ p6_2_stmt`。 -/
theorem p6 : p6_stmt := ⟨p6_1, p6_2⟩

end

end awesome_exams.ma101a.midterm.y2022_fall.p6

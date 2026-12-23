module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma101a.final.y2024_fall.p6

open Filter
open scoped Topology BigOperators

@[expose] public section

/-!
# MA101a 2024 秋 期末 第 6 题（含参三角积分的极限）

原题面：设 $f(x)$ 在区间 $[0,\frac{\pi}{2}]$ 上连续（注：原卷写作 $[0,1]$），证明：
$$\lim \limits_{n \to \infty}
\left(\int_0^{\frac{\pi}{2}} n\sin x\cos^{n-1}x\cdot f(x)\, dx\right)=f(0).$$

形式化约定与定义域修正说明：

- **题面定义域不一致**：题面称 $f$ 在 $[0,1]$ 上连续，但积分区间为 $[0,\frac{\pi}{2}]$，
  其中 $\frac{\pi}{2}>1$，$f$ 在 $(1,\frac{\pi}{2}]$ 上未被题面定义。
  为使命题有明确意义，这里把“$f$ 在 $[0,1]$ 上连续”修正为
  `ContinuousOn f (Set.Icc 0 (Real.pi / 2))`（在积分实际涉及的整个区间
  $[0,\frac{\pi}{2}]$ 上连续）；这是对题面笔误的必要修正，并不改变原意。
- 积分核记为 $K_n(x)=n\sin x\cos^{n-1}x$，指数 `n - 1` 为自然数减法
  （$n=0$ 时按 `0` 处理，不影响 $n\to\infty$ 极限）。
- 结论编码为
  `Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(Real.pi / 2), (n : ℝ) * Real.sin x *
  (Real.cos x) ^ (n - 1) * f x) atTop (𝓝 (f 0))`。
-/

/-- 第 6 题：若 $f$ 在 $[0,\frac{\pi}{2}]$ 上连续，则
$$\lim_{n\to\infty}\int_0^{\frac{\pi}{2}}
n\sin x\cos^{n-1}x\, f(x)\,dx = f(0).$$ -/
abbrev p6_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    ContinuousOn f (Set.Icc 0 (Real.pi / 2)) →
    Tendsto
      (fun n : ℕ =>
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          (n : ℝ) * Real.sin x * (Real.cos x) ^ (n - 1) * f x)
      atTop (𝓝 (f 0))

end

end awesome_exams.ma101a.final.y2024_fall.p6

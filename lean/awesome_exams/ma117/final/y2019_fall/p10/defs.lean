module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p10

@[expose] public section

/-!
# MA117 2019 秋 期末 第 10 题

题面：一个 $1600\,\mathrm{L}$ 的水箱半满，即装有 $800\,\mathrm{L}$ 清水。
$t=0$ 时，浓度 $0.0625\,\mathrm{kg/L}$ 的盐溶液以 $16\,\mathrm{L/min}$
流入，混合液以 $8\,\mathrm{L/min}$ 泵出。当水箱装满时，其中含盐多少千克？

建模与独立核算：
- $t$ 时刻体积 $V(t)=800+(16-8)t=800+8t$，故装满时刻由
  $V(t)=1600$ 得 $t=100\,\mathrm{min}$；
- 设 $y(t)$ 为 $t$ 时刻含盐量（kg），则 $y(0)=0$，且
  $$y'(t)=0.0625\cdot16-\frac{y(t)}{V(t)}\cdot8
  =1-\frac{y(t)}{100+t};$$
- 改写为 $((100+t)y(t))'=100+t$，积分并用 $y(0)=0$ 得
  $y(t)=\frac{t^2/2+100t}{100+t}$；
- 因而 $y(100)=\frac{5000+10000}{200}=75$（kg）。

注意：参考答案中写成 $y(100)=100$ 是算术笔误；按上述独立求解应为 $75$ kg。

形式化约定：
- `tankVolume t` 为体积 $800+8t$；
- `SaltIVP y` 表示 $y(0)=0$ 且在 $[0,100]$ 上满足上述微分方程；
- 命题断言 `tankVolume 100 = 1600`，且任何满足该初值问题的可微函数
  $y$ 都满足 $y(100)=75$。
-/

/-- 水箱在 $t$ 时刻的液体体积 $V(t)=800+8t$（升）。 -/
def tankVolume (t : ℝ) : ℝ :=
  800 + 8 * t

/-- 含盐量 $y(t)$ 满足的初值问题（在 $[0,100]$ 上）：
流入盐速率为 $0.0625\cdot16$，流出盐速率为 $(8/V(t))\,y(t)$。 -/
def SaltIVP (y : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 100,
      HasDerivAt y
        ((0.0625 : ℝ) * 16 - (8 / tankVolume t) * y t) t

/-- 初值问题的显式解
$y(t)=\frac{t^2/2+100t}{100+t}$。 -/
noncomputable def saltSolution (t : ℝ) : ℝ :=
  (t ^ 2 / 2 + 100 * t) / (100 + t)

end

end awesome_exams.ma117.final.y2019_fall.p10

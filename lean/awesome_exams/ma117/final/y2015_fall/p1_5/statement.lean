module

public import awesome_exams.ma117.final.y2015_fall.p1_5.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p1_5

@[expose] public section

/-!
# MA117 2015 秋 期末 选择题 1-5

原题面：函数 $y=x^2 e^{-x}$ 的图像在 $(1,2)$ 内是
- (A) 单调减少且向上凹（concave up）；
- (B) 单调增加且向上凹（concave up）；
- (C) 单调减少且向下凹（concave down）；
- (D) 单调增加且向下凹（concave down）。

正确选项为 **(D)**：单调增加且向下凹。

计算：$y'=(2x-x^2)e^{-x}=x(2-x)e^{-x}$。对 $x\in(1,2)$，有 $x>0$ 且
$2-x>0$，故 $y'>0$，函数严格单调增加。又
$y''=(x^2-4x+2)e^{-x}$。对 $x\in(1,2)$，
$x^2-4x+2=(x-2)^2-2$；因 $1<x<2$ 时 $0<(x-2)^2<1$，故
$(x-2)^2-2<-1<0$，从而 $y''<0$，
图像向下凹（concave down）。故 (D) 正确。

形式化约定：
- 函数定义在 `defs.lean` 的 `curve15`；
- “单调增加”用导数正号（在开区间 $(1,2)$ 上 `deriv curve15 x > 0`）并附加
  `StrictMonoOn curve15 (Set.Ioo 1 2)` 直接表达严格递增；
- “向下凹（concave down）”用二阶导数负号 `deriv (deriv curve15) x < 0`
  （对一切 $x\in(1,2)$）并附加 `StrictConcaveOn ℝ (Set.Ioo 1 2) curve15` 直接表达严格凹；
- 开区间 $(1,2)$ 写成 `Set.Ioo (1 : ℝ) 2`。
-/

/-- 第 1-5 题（正确选项 D）：$y=x^2e^{-x}$ 在开区间 $(1,2)$ 上严格单调增加
且二阶导数恒负（严格向下凹）。 -/
abbrev p1_5_stmt : Prop :=
  (∀ x : ℝ, x ∈ Set.Ioo (1 : ℝ) 2 →
    0 < deriv curve15 x ∧ deriv (deriv curve15) x < 0) ∧
    StrictMonoOn curve15 (Set.Ioo (1 : ℝ) 2) ∧
    StrictConcaveOn ℝ (Set.Ioo (1 : ℝ) 2) curve15

end

end awesome_exams.ma117.final.y2015_fall.p1_5

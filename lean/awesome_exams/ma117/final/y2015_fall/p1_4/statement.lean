module

public import awesome_exams.ma117.final.y2015_fall.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p1_4

@[expose] public section

/-!
# MA117 2015 秋 期末 选择题 1-4

原题面：曲线 $y=x\ln x$ 的平行于直线 $x-y+1=0$ 的切线方程为
- (A) $y=x-1$；
- (B) $y=-(x+1)$；
- (C) $y=(\ln x-1)(x-1)$；
- (D) $y=x$。

正确选项为 **(A)** $y=x-1$。

计算：直线 $x-y+1=0$ 即 $y=x+1$，斜率为 $1$。曲线定义域为 $x>0$，
$y'=\ln x+1$。令 $y'=1$ 得 $\ln x=0$，故切点横坐标唯一为 $x_0=1$，
纵坐标 $y(1)=0$，斜率为 $1$，切线方程为 $y=0+1\cdot(x-1)=x-1$。

形式化约定：
- 曲线与切线分别定义在 `defs.lean` 的 `curve14` 与 `tangentLine14` 中；
- “平行于直线 $x-y+1=0$”即切线斜率为 $1$，写成 `deriv curve14 x₀ = 1`；
- 命题断言：在 $x_0=1$ 处导数为 $1$、切线方程为 $y=x-1$，且平行于给定直线的
  切点横坐标唯一为 $x_0=1$。
-/

/-- 第 1-4 题（正确选项 A）：曲线 $y=x\ln x$ 的斜率为 $1$ 的切线唯一地在
$x_0=1$ 处取得，其方程为 $y=x-1$。 -/
abbrev p1_4_stmt : Prop :=
  deriv curve14 1 = 1 ∧
    tangentLine14 1 = (fun x : ℝ => x - 1) ∧
    (∀ x₀ : ℝ, 0 < x₀ → deriv curve14 x₀ = 1 → x₀ = 1)

end

end awesome_exams.ma117.final.y2015_fall.p1_4

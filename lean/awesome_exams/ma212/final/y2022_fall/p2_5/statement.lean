module

public import awesome_exams.ma212.final.y2022_fall.p2_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p2_5

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 填空题 2-5

原题面：设随机变量 $(X,Y)$ 在单位圆 $D:X^2+Y^2\le1$ 内服从均匀分布，
则 $X$ 和 $Y$ 的相关系数 $\rho_{XY}=\underline{\quad\quad\quad}$。

独立计算与答案：由对称性 $E[X]=E[Y]=E[XY]=0$，故协方差为 $0$；
又 $E[X^2]=E[Y^2]=1/4>0$，所以相关系数 $\rho_{XY}=0$。

形式化约定：命题断言在 `uniformDisk` 下，坐标投影 $X,Y$ 的方差均严格为正，
协方差与相关系数均为 $0$。
-/

/-- 填空题 2-5：单位圆盘均匀分布下 $X$ 与 $Y$ 的方差均严格为正，
协方差、相关系数均为 $0$。 -/
abbrev p2_5_stmt : Prop :=
  0 < variance (fun p : ℝ × ℝ => p.1) uniformDisk ∧
    0 < variance (fun p : ℝ × ℝ => p.2) uniformDisk ∧
    ProbabilityTheory.covariance (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2) uniformDisk = 0 ∧
    correlation (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2) uniformDisk = 0

end

end awesome_exams.ma212.final.y2022_fall.p2_5

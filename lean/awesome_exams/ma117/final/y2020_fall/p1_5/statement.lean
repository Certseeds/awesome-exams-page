module

public import awesome_exams.ma117.final.y2020_fall.p1_5.defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA117 2020 秋 期末 第 1-5 题（选择题）

原题面：反常积分 $\int_0^{+\infty}\frac{\arctan(x^2)}{x^k}\,dx$ 收敛时，
常数 $k$ 应满足（ ）。
选项：(A) $k<1$，(B) $k>3$，(C) $1<k<2$，(D) $1<k<3$。

正确选项：(D) $1<k<3$。

命题 `p1_5_stmt` 断言：对实数 $k$，被积函数在 $(0,+\infty)$ 上可积（因被积函数
恒正，等价于反常积分收敛）当且仅当 $1<k<3$。
-/

/-- 第 1-5 题：$\int_0^{+\infty}\frac{\arctan(x^2)}{x^k}\,dx$ 收敛
当且仅当 $1<k<3$（对应选项 (D)）。 -/
abbrev p1_5_stmt : Prop :=
  ∀ k : ℝ,
    MeasureTheory.IntegrableOn (fun x : ℝ => integrand1_5 k x) (Set.Ioi (0 : ℝ)) ↔
      1 < k ∧ k < 3

end

end awesome_exams.ma117.final.y2020_fall.p1_5

module

public import awesome_exams.ma117.final.y2020_fall.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p2_2

@[expose] public section

/-!
# MA117 2020 秋 期末 第 2-2 题（填空题）

原题面：设 $f'(0)=3,\ f''(0)=5,\ f'(1)=-4,\ f''(1)=-7$，令 $g(x)=f(\ln x)$，
则 $g''(1)=\underline{\quad\quad}$。

答案：$2$。

命题 `p2_2_stmt` 断言：在 $f$ 于 $0,1$ 附近二阶可导且满足题设各导数值时，
$g''(1)=2$，其中 $g(x)=f(\ln x)$，$g''(1)$ 写作 `deriv (deriv (g2_2 f)) 1`。
计算由链式法则：
$g''(x)=\frac{f''(\ln x)-f'(\ln x)}{x^2}$，故
$g''(1)=f''(0)-f'(0)=5-3=2$。
-/

/-- 第 2-2 题：$g(x)=f(\ln x)$ 满足 $g''(1)=2$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    TwiceDifferentiableAt2_2 f 0 → TwiceDifferentiableAt2_2 f 1 →
    deriv f 0 = 3 → deriv (deriv f) 0 = 5 →
    deriv f 1 = -4 → deriv (deriv f) 1 = -7 →
    deriv (deriv (g2_2 f)) 1 = 2

end

end awesome_exams.ma117.final.y2020_fall.p2_2

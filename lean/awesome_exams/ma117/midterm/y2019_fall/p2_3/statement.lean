module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p2_3

@[expose] public section

open Filter Topology

/-!
# 2019 秋 MA117 期中 第 2-3 题（选择题）

原题面：设 $f(x)$ 二阶可导，$f'(0)=0$ 且
$\lim_{x \to 0} \dfrac{f''(x)}{x}=1$。

- (A) $f(0)$ 是极小值
- (B) $f(0)$ 是极大值
- (C) $(0, f(0))$ 是曲线的拐点
- (D) $(0, f(0))$ 既非极值点也非拐点

官方答案：C。

`p2_3_stmt` 用二阶导数在 `0` 左侧邻域严格负、右侧邻域严格正
精确刻画拐点 `(0, f(0))`（凹凸性在此点两侧相反），避免定义歧义。
由极限保号性（极限 `1 > 1/2`）即得存在 `r > 0` 使结论成立。
-/

/-- 第 2-3 题：`f''(x)/x → 1` 蕴含 `(0, f 0)` 两侧二阶导异号（选项 C）。 -/
abbrev p2_3_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    Differentiable ℝ f →
      Differentiable ℝ (deriv f) →
        deriv f 0 = 0 →
        Filter.Tendsto (fun x : ℝ => deriv (deriv f) x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) →
        ∃ r : ℝ,
          0 < r ∧
            (∀ x ∈ Set.Ioo (-r : ℝ) 0, deriv (deriv f) x < 0) ∧
            ∀ x ∈ Set.Ioo (0 : ℝ) r, 0 < deriv (deriv f) x

end

end awesome_exams.ma117.midterm.y2019_fall.p2_3

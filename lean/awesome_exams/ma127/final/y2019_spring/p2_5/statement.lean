module

public import awesome_exams.ma127.final.y2019_spring.p2_5.defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p2_5

@[expose] public section

/-!
# MA127 2019 春 期末 选择题 2-5

原题面：若函数 $f(x,y)$ 具有连续的一阶偏导数，且
$\partial f/\partial x>0$、$\partial f/\partial y<0$ 对一切 $(x,y)\in\mathbb R^2$
成立，则下列哪个正确？
- (A) $f(0,0)>f(1,1)$；
- (B) $f(0,0)<f(1,1)$；
- (C) $f(0,1)>f(1,0)$；
- (D) $f(0,1)<f(1,0)$。

答案：**(D)**。

分析：沿 $y$ 方向（固定 $x$）$f$ 严格递减，沿 $x$ 方向（固定 $y$）严格递增：
$$f(0,1)<f(1,1)<f(1,0),$$
故 D 正确；A、B 比较的两个点各有一增一减方向，不能确定；C 与 D 相反。

形式化约定：
- 偏导数定义在 `defs.lean` 的 `partialX2_5`、`partialY2_5`；
- “具有连续的一阶偏导数”用 `ContDiff ℝ 1 f` 表示（一阶连续可微）；
- 命题断言正确选项 (D) 的结论 `f(0,1)<f(1,0)`（亦直接排除 C），同时分别给出满足前提的
  $C^1$ 函数反例排除选项 (A) 与选项 (B)。
-/

/-- 第 2-5 题（正确选项 D，并排除 A/B）：若 $f$ 一阶连续可微且 $f_x>0$、$f_y<0$
处处成立，则 $f(0,1)<f(1,0)$；且分别存在满足条件的 $C^1$ 函数否定 (A) 与 (B)。 -/
abbrev p2_5_stmt : Prop :=
  (∀ f : ℝ × ℝ → ℝ,
    ContDiff ℝ 1 f →
    (∀ p : ℝ × ℝ, 0 < partialX2_5 f p) →
    (∀ p : ℝ × ℝ, partialY2_5 f p < 0) →
    f ((0 : ℝ), (1 : ℝ)) < f ((1 : ℝ), (0 : ℝ))) ∧
  (∃ f : ℝ × ℝ → ℝ,
    ContDiff ℝ 1 f ∧
    (∀ p : ℝ × ℝ, 0 < partialX2_5 f p) ∧
    (∀ p : ℝ × ℝ, partialY2_5 f p < 0) ∧
    ¬ (f ((0 : ℝ), (0 : ℝ)) > f ((1 : ℝ), (1 : ℝ)))) ∧
  (∃ f : ℝ × ℝ → ℝ,
    ContDiff ℝ 1 f ∧
    (∀ p : ℝ × ℝ, 0 < partialX2_5 f p) ∧
    (∀ p : ℝ × ℝ, partialY2_5 f p < 0) ∧
    ¬ (f ((0 : ℝ), (0 : ℝ)) < f ((1 : ℝ), (1 : ℝ))))

end

end awesome_exams.ma127.final.y2019_spring.p2_5

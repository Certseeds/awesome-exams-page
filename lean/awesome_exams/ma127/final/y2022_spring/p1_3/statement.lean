module

public import awesome_exams.ma127.final.y2022_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p1_3

open scoped Topology

@[expose] public section

/-!
# MA127 2022 春 期末 选择题 1-3

题面：若 $f(x,y)$ 在 $(x_0,y_0)$ 处有偏导数，则

- (A) $f(x,y)$ 在 $(x_0,y_0)$ 附近有界
- (B) $f(x,y)$ 在 $(x_0,y_0)$ 附近连续
- (C) $f(x,y_0)$ 在 $x_0$ 连续，$f(x_0,y)$ 在 $y_0$ 连续
- (D) $f(x,y)$ 在 $(x_0,y_0)$ 连续

正确选项为 (C)：偏导数存在意味着一元切片在对应点可导，从而连续。
(A)(B)(D) 均不必然成立，例如
$f(x,y)=\dfrac{xy}{(x^2+y^2)^2}$（原点取值 $0$）在原点两偏导数均存在，
但在原点任意邻域内无界且不连续。
-/

/-- 1-3 题：两偏导数存在蕴含两坐标方向切片连续 (C)，且存在反例同时否定局部有界 (A)、邻域连续 (B) 与该点连续 (D)。 -/
abbrev p1_3_stmt : Prop :=
  (∀ (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ),
    partialDerivExistsX f (x0, y0) →
      partialDerivExistsY f (x0, y0) →
        ContinuousAt (fun x : ℝ => f (x, y0)) x0 ∧
          ContinuousAt (fun y : ℝ => f (x0, y)) y0) ∧
    (∃ f : ℝ × ℝ → ℝ, ∃ p : ℝ × ℝ,
      partialDerivExistsX f p ∧
        partialDerivExistsY f p ∧
          ¬ (∃ U ∈ 𝓝 p, Bornology.IsBounded (f '' U)) ∧
            ¬ ContinuousAt f p)

end

end awesome_exams.ma127.final.y2022_spring.p1_3

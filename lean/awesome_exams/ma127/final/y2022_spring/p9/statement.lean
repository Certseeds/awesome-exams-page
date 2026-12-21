module

public import awesome_exams.ma127.final.y2022_spring.p9.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p9

@[expose] public section

/-!
# MA127 2022 春 期末 第九题

题面：求函数 $f(x,y)=3x^2+4xy$ 在区域
$R: x^2+y^2\le1$ 上的最大值与最小值。

内部驻点为 $(0,0)$，$f(0,0)=0$（鞍点）；
边界上用 Lagrange 乘子法得候选点 $\pm(2/\sqrt5,1/\sqrt5)$
与 $\pm(1/\sqrt5,-2/\sqrt5)$，函数值分别为 $4$ 与 $-1$。
命题同时断言：$f$ 在 $R$ 上介于 $-1$ 与 $4$ 之间，
最大值 $4$、最小值 $-1$ 分别在上述两对点取得，且这些点就是全部最值点。
-/

/-- 第九题：$f$ 在闭圆盘上的最大值为 $4$、最小值为 $-1$，并给出全部最值点（均位于区域内）。 -/
abbrev p9_stmt : Prop :=
  (∀ p : ℝ × ℝ, p ∈ region9 → (-1 : ℝ) ≤ f9 p ∧ f9 p ≤ 4) ∧
    pt9_max1 ∈ region9 ∧
      pt9_max2 ∈ region9 ∧
        pt9_min1 ∈ region9 ∧
          pt9_min2 ∈ region9 ∧
            f9 pt9_max1 = 4 ∧
              f9 pt9_max2 = 4 ∧
                f9 pt9_min1 = -1 ∧
                  f9 pt9_min2 = -1 ∧
                    (∀ p : ℝ × ℝ, p ∈ region9 → f9 p = 4 →
                      p = pt9_max1 ∨ p = pt9_max2) ∧
                      (∀ p : ℝ × ℝ, p ∈ region9 → f9 p = -1 →
                        p = pt9_min1 ∨ p = pt9_min2)

end

end awesome_exams.ma127.final.y2022_spring.p9

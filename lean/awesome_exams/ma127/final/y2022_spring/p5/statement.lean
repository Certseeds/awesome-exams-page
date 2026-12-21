module

public import awesome_exams.ma127.final.y2022_spring.p5.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p5

@[expose] public section

/-!
# MA127 2022 春 期末 第五题

题面：函数 $f(x,y)=xy+y^2$ 在 $P(3,2)$ 处沿哪些方向的方向导数为零？

$\nabla f=(y,x+2y)$，在 $P(3,2)$ 处 $\nabla f=(2,7)$。
方向导数 $D_u f(3,2)=2u_1+7u_2$，对单位向量 $u$ 其为零当且仅当
$u=\pm(-7,2)/\sqrt{53}$。
-/

/-- 第五题：$\pm(-7,2)/\sqrt{53}$ 均为单位向量，且在 $P(3,2)$ 处方向导数为零的单位方向恰为这两个向量。 -/
abbrev p5_stmt : Prop :=
  ((-7 : ℝ) / Real.sqrt 53) ^ 2 + ((2 : ℝ) / Real.sqrt 53) ^ 2 = 1 ∧
    ((7 : ℝ) / Real.sqrt 53) ^ 2 + ((-2 : ℝ) / Real.sqrt 53) ^ 2 = 1 ∧
      ∀ v : ℝ × ℝ,
        v.1 ^ 2 + v.2 ^ 2 = 1 →
          (dirDeriv5 ((3 : ℝ), (2 : ℝ)) v = 0 ↔
            (v.1 = (-7 : ℝ) / Real.sqrt 53 ∧
                v.2 = (2 : ℝ) / Real.sqrt 53) ∨
              (v.1 = (7 : ℝ) / Real.sqrt 53 ∧
                v.2 = (-2 : ℝ) / Real.sqrt 53))

end

end awesome_exams.ma127.final.y2022_spring.p5

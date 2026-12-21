module

public import awesome_exams.ma127.final.y2023_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p1_1

@[expose] public section

/-!
# MA127 2023 春 期末 选择题 1-1

题面：下列哪一个向量与曲线
$\mathbf r(t)=\left(1+\frac{1}{t^{2}}\right)\mathbf i
  +\left(1-\frac{3}{t}\right)\mathbf j+t^{2}\mathbf k$
在点 $P=(2,-2,1)$ 处的切线垂直？

- (A) $v=\langle 1,2,1\rangle$
- (B) $v=\langle 1,2,2\rangle$
- (C) $v=\langle -1,-2,2\rangle$
- (D) $v=\langle -1,-2,-2\rangle$

独立计算：由 $1+1/t^2=2$、$1-3/t=-2$、$t^2=1$ 得 $t=1$，
$\mathbf r'(t)=\langle-2/t^3,\ 3/t^2,\ 2t\rangle$，
故 $\mathbf r'(1)=\langle-2,3,2\rangle$。
与四个选项的内积依次为 $6,\ 8,\ 0,\ -8$，仅 (C) 为零。
正确选项为 (C)。
-/

/-- 1-1 题：点 $P$ 唯一对应参数 $t=1$，且四个选项向量中恰有 (C) 与该处切向量正交。 -/
abbrev p1_1_stmt : Prop :=
  curve11 1 = point11 ∧
    (∀ t : ℝ, curve11 t = point11 → t = 1) ∧
      dot3 tangent11 optionA11 ≠ 0 ∧
        dot3 tangent11 optionB11 ≠ 0 ∧
          dot3 tangent11 optionC11 = 0 ∧
            dot3 tangent11 optionD11 ≠ 0

end

end awesome_exams.ma127.final.y2023_spring.p1_1

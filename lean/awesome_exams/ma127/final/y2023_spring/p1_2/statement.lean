module

public import awesome_exams.ma127.final.y2023_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p1_2

@[expose] public section

/-!
# MA127 2023 春 期末 选择题 1-2

题面：函数 $f(x,y,z)=x^{2}y+z^{2}$ 在点 $(1,2,0)$ 处沿向量
$v=\langle1,2,2\rangle$ 的方向的方向导数是

- (A) 12
- (B) 6
- (C) 4
- (D) 2

独立计算：$\nabla f=(2xy,\ x^2,\ 2z)$，
$\nabla f(1,2,0)=(4,1,0)$，单位方向 $v/|v|=(1/3,2/3,2/3)$，
故方向导数 $=4\cdot\frac13+1\cdot\frac23+0=2$。
正确选项为 (D)。
-/

/-- 1-2 题：沿 $v$ 方向的方向导数等于 $2$。 -/
abbrev p1_2_stmt : Prop :=
  dirDeriv12 unitDir12 = 2

end

end awesome_exams.ma127.final.y2023_spring.p1_2

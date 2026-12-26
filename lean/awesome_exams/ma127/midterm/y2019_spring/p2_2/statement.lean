module

public import awesome_exams.ma127.midterm.y2019_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p2_2

@[expose] public section

/-!
# MA127 2019 春 期中 选择题 2-2

原题面：两直线
$l_1:\ x=t,\ y=2t,\ z=-t$ 与
$l_2:\ x=1-2t,\ y=t,\ z=-1+t$ 的位置关系是
(A) 平行；(B) 正交；(C) 相交；(D) 异面。

答案：**(D) 异面（skew）**。方向向量
$v_1=(1,2,-1)$、$v_2=(-2,1,1)$ 不成比例，故不平行；
若相交，联立 $x,y,z$ 得 $t=1-2s,\ 2t=s,\ -t=-1+s$，
由前两式 $t=\frac15$、$s=\frac25$，代入第三式不成立（或
$y$ 与 $z$ 分别给出 $t=0$ 与 $t=\frac13$ 矛盾），故不相交。
$\mathbb R^3$ 中既不平行又不相交的两直线即异面；
混合积 $\det((1,0,-1),v_1,v_2)=-2\ne0$ 也印证异面。

形式化约定：
- 命题合取三条：方向向量不成比例（不平行）、两参数化无公共点
  （不相交）、混合积非零（不共面）；
- 各对象见 `defs.lean`。
-/

/-- 第 2-2 题（正确选项 D）：$l_1$ 与 $l_2$ 不平行、不相交且异面。 -/
abbrev p2_2_stmt : Prop :=
  (¬ ∃ c : ℝ, dir1 = c • dir2) ∧
    (¬ ∃ t s : ℝ, l1 t = l2 s) ∧
    det3 (fun i : Fin 3 => l2 0 i - l1 0 i) dir1 dir2 ≠ 0

end

end awesome_exams.ma127.midterm.y2019_spring.p2_2

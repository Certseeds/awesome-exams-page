# agents.md

1. 这是上游项目[Awesome-Exams](https://github.com/Certseeds-Fork/awesome-exams/)的fork, 同样使用CC BY-NC-SA 4.0协议, 目标是保存markdown格式的awesome-exams内容, 同时以其为基础构建静态站点.
2. 本项目使用github markdown风格+latex表示数学公式, 并使用vitepress构建
3. 本仓库中应该遵守 `1.` `2. `等大题题目重构为 ## 一(中文) 换行 题目描述(如果没有不要造出来)
4. 本仓库中应该遵守小题目重构为 `### ${大题阿拉伯数字序号}-${小题阿拉伯数字序号}`的方式
5. 禁止通过脚本来实现校对, 所有的校对需要通过模型来实现
6. ASK模式下应该给出最小修复建议, 而不是过长的修复.
7. 模型禁止编辑`README.md`文件
8. 不需要对标题进行编辑

> 下面是markdown+ $\LaTex$ 文件校对需要参考的细节

1. `\left` `\right` 如果不需要括号, 需要写成 `\left.` `\right.`
2. `\left(` 如果与`\begin`块有关则不可取代, 其他场景可以替换为 `(`, 同理对`\right)`
  2.1 `\left[` 如果与`\begin`块有关则不可取代, 其他场景可以替换为 `[`, 同理对`\right]`
  2.2 `\left{` 如果与`\begin`块有关则不可取代, 其他场景可以替换为 `{`, 同理对`\right}`
  2.3 `\left|` 如果与`\begin`块有关则不可取代, 其他场景可以替换为 `|`, 同理对`\right|`
  2.4 以此类推
3. 不能使用`\boldsymbol{v}`, 不支持`\boldsymbol`
4. 需要将 `\begin{array}{ccc|c}`里面的cc数量对齐, 下面每一行有x个&, 这里就得有 x+1个c
5. `\begin{array}{ccc:c}`里面不能用`:`, 只能用`|`
6. 不能使用 `\tag{}`, 建议用 `\quad \quad \quad (1)`
7. `\rvert\` 替换为 `\mid`, `\lvert\` 替换为 `\mid`
8. 需要确保$$$$符号之间的多行公式没有空行
9. 不需要将 $f^{\prime}(x)$ 改为 $f'(x)$
10. 填空题使用 $\underline{\quad\quad\quad}$ 表示待填空白
11. 在四个美元符号（$$$$）之间，不要使用 `\text{中文字符}`，即使加了xeCJK也会随机弹出warning，还会出现白框问题
12. 四个美元符号之间最好不要带空格，最多加一行`\quad`分割

## 环境

> see skills in @.agents/skills

### 前置工具

+ pnpm : JS 依赖
+ uv: 全部 Python 环境
+ JDK: 仅 Java 题目的编译/运行验证

### 一次性初始化

三层环境彼此独立，各自只装一次；**全部在仓库根目录执行**：

```bash
# 1) JS 依赖 -> node_modules/
pnpm install

# 2) 根 Python 环境 -> ./.venv（pyproject 声明 ipykernel/matplotlib/numpy/sympy，锁在 uv.lock）
uv sync

# 3) jupyter/ 子项目环境 -> jupyter/.venv
#    会先跑 prejupyter:init（uv python install 3.12），再跑 uv sync --no-dev
pnpm --dir jupyter run jupyter:init
```

notebook MCP 所需的 dev 组（`cursor-notebook-mcp`）不在这一步安装，由 `pnpm jupyter:mcp` 内部的 `uv run --group dev` 在首次启动时按需补齐。

### 红线

1. 数学/notebook 校验一律 `uv run python3`；禁止 `uv run --with sympy --with numpy ...` 等临时方案，也禁止用系统 `python3`。
2. `cursor-notebook-mcp` 不兼容 `pydantic 2.12+`，`jupyter/pyproject.toml` 已钉 `pydantic==2.11.7`：禁止 `uv lock -U`，禁止手动升级依赖。
3. 禁止修改 `pnpm-workspace.yaml` 等配置（`overrides.vite: ^8.2.2`、`allowBuilds` 均为刻意设置）。

### 细节

1. 通过 MCP 编辑 notebook 时路径要相对仓库根并带课程子目录

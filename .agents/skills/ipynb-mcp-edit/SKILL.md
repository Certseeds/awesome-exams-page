---
name: ipynb-mcp-edit
description: 'Edit .ipynb Jupyter Notebook files through the local jupyter MCP server (cursor-notebook-mcp, streamable-http at http://127.0.0.1:32942/mcp) instead of editing raw JSON or whole-file overwrite. Use when creating, reading, adding/editing/deleting/moving/merging/splitting cells, changing cell types, clearing outputs, exporting, validating or searching a notebook under awesome-exams-page. Always edit the source notebook in its course directory at the repo root (e.g. CS109-计算机编程/CS109-2023春-期末.ipynb), never the generated jupyter/ mirror. Pace calls: put a short sleep between consecutive MCP operations and never fire high-frequency continuous writes.'
argument-hint: '目标 notebook 路径（相对仓库根的真实源文件，如 CS109-计算机编程/CS109-2023春-期末.ipynb），以及要做的编辑动作'
user-invocable: true
disable-model-invocation: false
---

# Edit Notebooks Through The jupyter MCP

本仓库的 `.ipynb` 一律通过本地 **jupyter MCP** 编辑，不要用文本编辑器整文件重写 notebook JSON。

## When to Use

- 需要新增 / 修改 / 删除 / 移动 / 合并 / 拆分 notebook 单元时。
- 需要清空输出、改 cell type、导出、校验 notebook 时。
- notebook 较大或结构复杂，整文件覆盖风险高时。
- 用 `math-md-to-sympy-notebook` 生成 notebook 之后，需要按单元做局部修补时。

不适用：改题面/答案 markdown（那用 read + edit）；只做内容审查（那用 `math-md-ipynb-review`）。

## Server Facts

- 客户端配置位置：
  - `.mcp.json` / `.claude/settings.json`：服务名 `jupyter`；
  - `.agents/plugins/jupyter-mcp/mcp_config.json`（Antigravity 项目插件）：服务名 `jupyter`；
  - `.vscode/mcp.json`：服务名 `jupyter-mcp-01`。
  - 若当前会话未暴露任何 `notebook_*` 工具，先提示用户确认客户端已启用对应的 `jupyter` MCP 配置，不要退回整文件重写 JSON。
- 地址：`http://127.0.0.1:32942/mcp`，transport 为 `streamable-http`。
- 版本：cursor-notebook-mcp 0.3.1，底层 FastMCP。
- 启动命令（在仓库根 `awesome-exams-page/` 下）：

  ```bash
  pnpm jupyter:mcp
  ```

- `Allowed Roots` 为仓库根目录，notebook 路径一律相对仓库根并带课程子目录。真实源文件示例：

  ```text
  CS109-计算机编程/CS109-2023春-期末.ipynb
  MA102a-数学分析II/midterm/MA102a-2025春-期中.ipynb
  ```

  漏掉课程子目录（例如只写 `CS109-2023春-期末.ipynb`）会报 `No such file or directory`。
- 只编辑仓库根下课程目录里的真实 notebook。`jupyter/<课程>/...` 是 `pnpm jupyter:build`（`.vitepress/run-jupyter.js`）把课程源目录复制进去的构建镜像，会被重新覆盖，不能作为编辑目标；`jupyter/editor.ipynb` 是 JupyterLite 编辑器模板，不是课程 notebook。
- 日志：`~/.cursor_notebook_mcp/server.log`。
- 下文用 `notebook_*` 指代 MCP 暴露的 notebook 工具；不同客户端可能带 `mcp__jupyter__` 前缀（如 Claude Code）。完整工具清单与参数以当前会话暴露的 schema 为准，不在此处逐个罗列。

## 核心约束：操作间必须留间隔

该 MCP 是单进程串行处理 notebook 文件 I/O 的服务，写操作是文件级读改写。**禁止连续高频调用**：

1. 任何会改文件的**写操作**（新增 / 修改 / 删除 / 移动 / 合并 / 拆分 / 改类型 / 复制 / 重命名 / 改元数据 / 清输出 / 批量加单元）之间，**至少 sleep 0.3–0.5 秒**：

   ```bash
   sleep 0.5
   ```

2. 批量加单元、批量清输出等重操作前后 **sleep 1 秒**。
3. **绝不并发写同一个 notebook**；改多个 notebook 时逐个文件串行处理。
4. 只读操作可以连发，但连续 3–5 次时插入一次 `sleep 0.2`。
5. 写完一个单元后不要立刻连续改下一个；先 sleep，读回确认后再决定下一步。

## Procedure

### 1. 确认服务在线

先探测，不要盲目调用：

```bash
curl -sS -D - -m 5 -X POST http://127.0.0.1:32942/mcp \
  -H 'Content-Type: application/json' \
  -H 'Accept: application/json, text/event-stream' \
  -d '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"probe","version":"0.1"}}}'
```

返回 `mcp-session-id` 和 `serverInfo.name = notebook_mcp` 即在线。若连不上，在仓库根下以**后台/daemon 方式**（或独立终端）启动，避免阻塞当前命令：

```bash
pnpm jupyter:mcp
```

等日志出现 `Uvicorn running on http://127.0.0.1:32942` 再继续。

### 2. 先读结构与路径上下文

1. `notebook_get_server_path_context`：确认 `allowed_roots` 与路径拼接方式。
2. `notebook_get_info` / `notebook_get_outline`：拿到 cell 数量、类型顺序、nbformat。
3. 需要具体内容再 `notebook_read_cell` / `notebook_read`，避免一开始整本读出来。
4. 两个只读调用之间可间隔 `sleep 0.2`。

### 3. 按单元编辑（不要整文件覆盖）

1. 插入新单元：`notebook_add_cell`，明确 `cell_type`、`source`、`insert_after_index`（`-1` 表示插到开头）。
2. 修改已有单元：`notebook_edit_cell`，只改目标 `cell_index`。
3. 删除 / 移动 / 改类型 / 合并 / 拆分 / 复制：用对应的 `notebook_*` cell 级工具；整本新建 / 重命名 / 删除用对应的生命周期工具。具体工具名与参数按当前会话的 schema 选。
4. 每个写操作后 `sleep 0.5`，再读回该单元确认落盘：

   ```text
   notebook_edit_cell -> sleep 0.5 -> notebook_read_cell（校验）
   ```

5. 不熟悉的 notebook 先 `notebook_read` 一次建立基线，但写入仍走 cell-level 工具。

### 4. 批量操作要降速

- 需要连续插入多个单元时，优先用 `notebook_bulk_add_cells` 一次完成，而不是 N 次 `notebook_add_cell` 连发。
- 若必须循环，每轮之间 `sleep 0.5`，并每 5 轮插入一次 `sleep 1`。
- 循环中途任何一次 `isError: true` 立即停止，先 `notebook_get_info` 检查文件是否仍有效，再决定是否继续。

### 5. 收尾必做

1. `notebook_validate` 校验 JSON / nbformat 完整性。
2. `notebook_get_info` 复核 cell 数、nbformat、metadata 是否符合预期。
3. 如本次只做内容编辑，确认没有引入多余输出；需要清理时用 `notebook_clear_all_outputs`（重操作，前后 sleep 1s）。
4. 涉及执行结果时用 `notebook_read_cell_output` 抽查，不要凭印象。

## Repository Constraints

- 遵守仓库根目录 `AGENTS.md` 中的格式、LaTeX 与环境红线（包括不编辑 `README.md`、不用脚本批量校对、不用 `\boldsymbol`/`\tag`/`\text{中文}`、`$$` 之间不留空行等）。
- notebook 路径使用仓库根下的真实源文件（如 `MA111-高等代数II/final/MA111-2024春-期末.ipynb`）；不要编辑 `jupyter/` 下由构建脚本生成的镜像。
- 不借编辑 notebook 之名重写题面或答案的 markdown 内容；内容性问题按 `AGENTS.md` 规范做最小修复。
- 编辑阶段可用 `notebook_clear_all_outputs` 做单元/编辑期清输出；准备提交前的文件级内核元数据（`kernelspec`、`widgets`、`language_info`）与输出统一清理请交由 `ipynb-kernel-clear` skill。

## Completion Checklist

- 服务在线；路径相对仓库根并带课程子目录，指向真实源文件而非 `jupyter/` 镜像。
- 所有写操作之间至少 `sleep 0.3–0.5`，批量/重操作 `sleep 1`。
- 没有并发写同一 notebook，没有连续高频写操作。
- 每处写入都已读回对应单元确认。
- 结束时已 `notebook_validate` + `notebook_get_info` 复核。
- 未改动无关文件，未编辑 `README.md`。

## Example Requests

- 在 `MA102a-数学分析II/midterm/MA102a-2025春-期中.ipynb` 第 3 个单元后插入一段 SymPy 校验代码。
- 把 `MA102a-数学分析II/midterm/MA102a-2023春-期中-2.ipynb` 的第 5–7 个单元合并，并清掉所有输出后再提交。
- 读一下 `CS109-计算机编程/CS109-2023春-期末.ipynb` 的 outline，然后把所有 `markdown` 标题单元统一调整顺序。
- 清理 `MA111-高等代数II/final/MA111-2024春-期末.ipynb` 的全部输出并校验 notebook 结构。

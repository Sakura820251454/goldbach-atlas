# 提交跑通手册（周末自主用）

## 触发条件（满足任一）
A. main 出现 `Lib.Numerics.PsiBethe` 或 `allowedAxioms` 含 `psi_error_bound_094`
B. #7514 出现维护者分片流程答复
C. 连续两轮无 A/B 且无其它可行路线 → 走 Release 路径

## 路径 A：公理版提交
1. 确认触发：
   - curl raw `lean/Lib/Numerics/PsiBethe.lean` 或 `lean/Numerics/PsiBethe.lean` 非 404
   - 或 CheckLemma.allowedAxioms 含 psi_error_bound
2. 将 `drafts/Taskc445_thin_axiom_draft.lean` 内容写入
   `lean/Conjectures/Cuts/Taskc445b93e5ccf44f59a402485.lean`
   - 若模块名是 `Numerics.psi_error_bound_094` 而非 `Lib.Numerics.*`，改 import 与限定名
   - 若公理带 `11 < x` 与 `x ≤ 10^19`，保持与冻结 statement 兼容（我们区间在其内）
3. 静态守卫自检：
   - 无 `"`、无 sorry/admit/axiom 关键字、import 仅顶部、无 native_decide
4. 确认 lease 仍在 `.git/goldbach-lease.json` 且 gap.id = c445...
5. `python tools/goldbach.py submit`（按 CLI 实际参数；提交前再读 --help）
6. **不推公开分支、不建 PR**，等 Jenkins ACCEPTED

## 路径 B：分片
按 #7514 维护者答复执行；若答复要求新格式，先改文件再 submit。

## 路径 C：Release 换题
1. 读 `drafts/RELEASE_NOTE_c445.md`，按 CLI release 参数附原因
2. `python tools/goldbach.py tasks --limit 20` **仅一次**
3. 选 3–5 候选：优先可行路线 + active_claims+pending 最少，同分比 points
4. **一次** `claim --candidates ID1 ID2 ...`
5. 成功后读 discussion.search_url，开新工作循环

## 禁止
- 定时刷接口、并行多 claim、反复 release/claim、追逐涨分
- 核验前推公开分支 / 开 PR
- 泄露 lease token

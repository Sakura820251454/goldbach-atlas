# Umou 仓库真伪审计（总控转录，子代理全文见会话）
三档分层判定：
1. 宣称层（v3 PDF/群消息）→ 不可信：11模块5991行中5模块2426行不存在（3565+2426=5991精确吻合=缺件被计入宣称）；Parseval墙/9190倍/+0.0991 在 Lean 零对应；README 88定理 vs 实际114；"公理审计完成"无产物；PDF 自身10模块5499行不自洽
2. 代码层 → 真：6模块3565行全部 lean -o exit 0（mathlib fc4f59e5+v4.36.0）、0 sorry、17关键定理仅标准三公理（独立复核）；证明体为真推导
3. b12效用 → 真但不对口为主：题型同族不同题（单侧全平方 vs 双侧Vaughan块）；**Umou不等式本身以假设字段存在未证**——勿引用"次弧地板已证"；可搬元素级工具：Farey覆盖/Dirichlet逼近(P1:56)、mod-q Plancherel+Bessel(P3:151/238)、gcd计数M²/G₀(G1:307)、UZP投影思想(P1:450)、条件归约拆题纪律
典型壳例：Pipeline4:480 weil_typeI_exponent_saving 名为Weil界实为3行linarith；bridgeAlpha_arc_minor_saving 把 o(n)剥离与次弧地板作假设字段
git：单提交一次性快照（formal@goldbach-umou.local，2026-12-06 00:00 统一时间戳）
上游引用：gaps.json靶ID/上游文件真实 ✓；ProbeTarget.lean/ThresholdGluing.lean 上游查无

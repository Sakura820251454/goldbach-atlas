# Release 说明草稿（仅在决定放弃本 lease 时使用）

reason: no_feasible_single_file_certificate
problem: goldbach
lemma: L-goldbach-cut-c445b93e5ccf44f59a402485

说明：
1. 已在 #7514 提交可复核否定报告（comment 7407945377）：逐步证书 / W11b 全量 /
   #6706 单文件化（216.5 MiB）/ 网格 Abel seed 四条路线均被 2 MiB 下界排除。
2. θ 路线真值检验（Bonn PsiBounds + #7488 ψ−θ≥1.001√x）表明充分条件
   θ−n≤−0.074√n 数值为真，但全十年 cover 站数与 ψ 路线同阶，仍无合规载体。
3. 跟踪中：#7999 受信公理（若合入可用 15 行证明，草稿已备
   drafts/Taskc445_thin_axiom_draft.lean）；#7514 分片答复未出。
4. 释放以避免阻塞他人认领；若公理/分片落地可重新领取。

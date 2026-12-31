**r09 已完成，取得 H20 放宽模型下界。**

任意 20 阶 Hadamard 矩阵，在全图至多两对相消、每行每列至多一对时，仍至少需要 **100 门**。已解除固定配对、蝶形和深度限制。

因此，99 门程序必须至少有三对相消，或有两对集中在同一行或列。

- Lean 4.36.0 纯 Init，70 条定理，单核 `leanchecker` 全通过。
- 27 项破坏性负对照全部拒绝，冷审 `all_passed=true`。
- 三个目标的上界均未降低。零云计算，活动槽已清零。

[STATUS.md](r09_codex/STATUS.md) · [证明说明](r09_codex/BOUND.md) · [冷审回执](r09_codex/lead_audit/audit_r09_codex.json)
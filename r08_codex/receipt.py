"""Publish only when the monitored cold build has finished and its slot is free."""
import json,re,os,sys
from pathlib import Path
d=Path(sys.argv[1])
log=(d/'monitor.log').read_text()
m=re.fullmatch(r'peak_kib (\d+) exit 0\s*',log)
if not m or int(m.group(1))>2200*1024:raise RuntimeError(log[:400])
if (Path("slot")/"heavy.lock.holder").exists() or "0 active slots" not in (d/'slot.log').read_text():
    raise RuntimeError("slot not released")
r=json.loads((d/'checked.json').read_text())
r.update(all_passed=True,active_round_slots=0,peak_tree_kib=int(m.group(1)))
txt=json.dumps(r,indent=2,ensure_ascii=False)+'\n'
(d/'audit_r08_codex.json').write_text(txt)
dest=Path("lead_audit/audit_r08_codex.json")
if dest.exists():
    prev=json.loads(dest.read_text())
    for obj in (prev,r):obj.pop('peak_tree_kib')
    if prev!=r:raise RuntimeError("receipt differs")
else:
    with dest.open('x') as w:w.write(txt)
print("all_passed=true",r["total_rejections"],"rejections",m.group(1),"KiB peak")

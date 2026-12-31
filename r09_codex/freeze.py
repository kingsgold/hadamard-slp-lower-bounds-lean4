"""Keep only file measurements for the named read-only inputs."""
from pathlib import Path
import json, zlib
inputs=['../../AGENTS.md','../../shared/RESEARCH_PARADIGM_2026_12_PLUS_INP.md','../../shared/RESEARCH_HARVEST_2026_12.md','../r08_codex/STATUS.md','../r08_codex/BOUND.md','../r07_codex/METHOD.md','../r06_codex/BOUND.md']
def current():
    data={}
    for name in inputs:
        p=Path(name)
        b=p.read_bytes()
        data[name]=dict(size=len(b),crc32=zlib.crc32(b),modified_ns=p.stat().st_mtime_ns)
    return data
def verify():
    if current()!=json.loads(Path('inputs.json').read_text()):
        raise ValueError('read-only input changed')
    return len(inputs)
if __name__=='__main__':
    f=Path('inputs.json')
    if json.loads(f.read_text())!={x:Path(x).read_text() for x in inputs}:
        raise ValueError('initial input snapshot')
    f.write_text(json.dumps(current(),indent=2)+'\n')
    print(verify())

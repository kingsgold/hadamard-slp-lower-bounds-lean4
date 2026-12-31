from pathlib import Path
import json
files=['../../AGENTS.md','../../shared/RESEARCH_PARADIGM_2026_12_PLUS_INP.md','../../shared/RESEARCH_HARVEST_2026_12.md','../r08_codex/STATUS.md','../r08_codex/BOUND.md','../r07_codex/METHOD.md','../r06_codex/BOUND.md']
out=Path('inputs.json')
def inputs():
    return {s:Path(s).read_text() for s in files}
if __name__=='__main__':
    with out.open('x') as f:
        json.dump(inputs(),f,ensure_ascii=False)

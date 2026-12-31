"""Fresh, serial source build and per-module proof replay. Only the standard library."""
import json, os, re, signal, subprocess, sys, time
from pathlib import Path

ROOT=Path(__file__).resolve().parent
ORDER='Geometry Capacity Prices Local Panel Flow Bound Exact Circuit Integer'.split()
LEAN=['lean','-j1','-M960']
ALLOWED={'propext','Classical.choice','Quot.sound'}
MAX_KIB=2304*1024

def need(cond,why):
    if not cond: raise ValueError(why)

def rss_tree(pid):
    # Only descendants of the command started by this runner.
    base=Path('/proc')/str(pid)
    try:
        fields=(base/'status').read_text().splitlines()
        own=sum(int(z.split()[1]) for z in fields if z.startswith('VmRSS:'))
        children=set()
        for f in (base/'task').glob('*/children'):
            children.update(f.read_text().split())
    except (FileNotFoundError, ProcessLookupError):
        return 0
    return own+sum(rss_tree(c) for c in children)

def run(where,label,cmd,negative=None):
    logfile=where/(label+'.log')
    env=dict(os.environ,LEAN_PATH=str(where.resolve()),TMPDIR=str(where.resolve()))
    env.pop('LEAN_NUM_THREADS',None)
    start=time.monotonic()
    peak=0
    with logfile.open('x') as out:
        child=subprocess.Popen(cmd,cwd=where,env=env,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
        while child.poll() is None:
            peak=max(peak,rss_tree(child.pid))
            if peak>MAX_KIB or time.monotonic()-start>240:
                os.killpg(child.pid,signal.SIGKILL)
                child.wait()
                raise ValueError('resource ceiling '+label)
            time.sleep(.08)
    message=logfile.read_text()
    if negative:
        need(child.returncode==1 and re.search(negative,message) and
             not re.search('out of memory|maximum number|timeout|unknown module|unknown identifier|unknown constant|stack overflow|recursion depth',message,re.I),
             'wrong rejection '+label)
    else:
        need(child.returncode==0 and not re.search(r'(error|warning):',message),label)
    return message,peak

def replay(where):
    need(os.sched_getaffinity(0)=={0},'CPU affinity')
    need(os.environ['OMP_NUM_THREADS']=='1' and 'LEAN_NUM_THREADS' not in os.environ,'threads')
    sources={}
    names=[]
    for name in ORDER:
        text=(ROOT/'lean'/(name+'.lean')).read_text()
        need(not re.search(r'\b(sorry\w*|native_decide|admit|unsafe|axiom|opaque|partial|extern|implemented_by|run_tac|run_cmd|macro|elab)\b',text),'trust '+name)
        imports=re.findall('^import (.*)$',text,re.M)
        need(imports and all(x=='Init' or x in sources for x in imports),'imports '+name)
        names.extend(re.findall('^.*?\\btheorem (\\w+)',text,re.M))
        sources[name]=text
        (where/(name+'.lean')).write_text(text)
    for file in ['lean-toolchain','lakefile.toml']:
        (where/file).write_bytes((ROOT/'lean'/file).read_bytes())
    version,_=run(where,'version',['lean','--version'])
    need('version 4.36.0,' in version,'version')
    run(where,'lake',['lake','update'])
    need(json.loads((where/'lake-manifest.json').read_text())['packages']==[],'lake dependencies')
    ax='import Integer\n'+''.join('#print axioms H20.'+n+'\n' for n in names)
    need('integer100' in names and 'necessary99' in names and 'circuit100' in names and 'hundred' in names and len(names)==len(set(names)),'names')
    (where/'ProofAudit.lean').write_text(ax)
    records={}
    for m in ORDER+['ProofAudit']:
        _,ram=run(where,'build_'+m,LEAN+['-o',m+'.olean',m+'.lean'])
        log,peak=run(where,'replay_'+m,['taskset','-c','0','lake','env','leanchecker','-v',m])
        need(log.splitlines().count('replaying '+m)==1,'checker '+m)
        size=(where/(m+'.olean')).stat().st_size
        need(0<size<2*1024*1024,'module size')
        records[m]={'build_KiB':ram,'checker_KiB':peak,'olean_bytes':size,'replayed':True}
        print('replay',m,ram,peak,flush=True)
    report=(where/'build_ProofAudit.log').read_text()
    lines=report.splitlines()
    need(len(lines)==len(names),'print length')
    used=set()
    for n,line in zip(names,lines):
        pre="'H20."+n+"' "
        need(line.startswith(pre),'print '+n)
        if 'does not depend on any axioms' not in line:
            match=re.fullmatch(r'depends on axioms: \[(.*)\]',line[len(pre):])
            need(match,'parse axioms '+n)
            used.update(match[1].split(', '))
    need(used<=ALLOWED,'axioms')
    tests=[
        ('Local','price w k b ≤ 60 + price','price w k b ≤ 59 + price','gate59',r'decide.*failed|is false|reduced to'),
        ('Local','price w i e + price w (k-i)','1 + price w i e + price w (k-i)','share_bonus',r'decide.*failed|is false|reduced to'),
        ('Capacity','w = 5 then 3','w = 5 then 2','false_cap',r'unsolved goals|omega could not prove'),
        ('Exact','100 ≤ g','101 ≤ g','claim101',r'omega could not prove'),
        ('Exact','1 + 2 * total c','1 + 3 * total c','wrong_multiplicity',r'failed|mismatch'),
        ('Integer','3 ≤ tally s (miss h)','4 ≤ tally s (miss h)','require_four',r'mismatch|failed'),
        ('Circuit','((sign p x ++ sign q y)::v) (g+1)','((sign p x ++ sign q y)::v) g','free_gate',r'failed|mismatch|invalid'),
    ]
    rejects=[]
    for m,a,b,tag,expected in tests:
        need(sources[m].count(a)==1,'mutation '+tag)
        filename='Neg_'+tag+'.lean'
        (where/filename).write_text(sources[m].replace(a,b))
        run(where,'reject_'+tag,LEAN+[filename],expected)
        rejects.append(tag)
    for m,text in sources.items():
        need(text==(ROOT/'lean'/(m+'.lean')).read_text(),'source drift '+m)
    results={'version':'4.36.0','modules':records,'theorems':len(lines),'axioms':sorted(used),
        'compile_MiB':960,'tree_RSS_limit_KiB':MAX_KIB,'negative':rejects}
    (where/'lean.json').write_text(json.dumps(results,indent=2)+'\n')
    return results

if __name__=='__main__':
    replay(Path(sys.argv[1]).resolve())

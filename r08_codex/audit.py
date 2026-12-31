"""Cold audit. Run inside the round-local slot, with a new working directory."""
from pathlib import Path
import json, subprocess, sys, shutil, os, re, resource

here=Path.cwd()
base=Path(sys.argv[1]).resolve()
build=base/'lean'
py=sys.executable
modules=['Geometry','Logic','Net','Tree','Bound','Match']
def require(cond,why):
    if not cond:raise RuntimeError(why)
def run(name,cmd,cwd=here,fail=False):
    p=subprocess.run(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (base/(name+'.log')).write_text(p.stdout)
    if fail:
        require(p.returncode==1 and p.stdout.count("error:")==1 and
                "proved that the proposition" in p.stdout and p.stdout.strip().endswith("is false"),
                (name,"wrong rejection",p.returncode,p.stdout[:360]))
    else:
        require(p.returncode==0,(name,p.returncode,p.stdout[:420]))
    print(name,"rejected" if fail else "ok",flush=True)
    return p.stdout

require(os.sched_getaffinity(0)=={0} and os.nice(0)>=10 and os.getenv('OMP_NUM_THREADS')=='1',"local")
require(not os.getenv("LEAN_NUM_THREADS"),"threads")
require(not build.exists(),"cold directory")
build.mkdir()
forward=json.loads(run('forward',[py,'-I','-S','-B','verify.py']))
cold=json.loads(run('reverse',[py,'-I','-S','-B','cold.py']))
require(cold['matrices']==forward['matrices'],"forward and reverse")
require(cold['blocks']['16']['gates']==76 and cold['blocks']['20']['gates']==100,"projection")
require(cold['proof']=={'split':3899,'stop':3900,'depth':73},"tree shape")
for source in ('verify','geometry','catalog','cover','emit','geo_emit'):
    shutil.copyfile(source+'.py',base/(source+'.py'))
run('generate',[py,'-B','-S','emit.py'],base)
run('geotable',[py,'-B','-S','geo_emit.py'],base)
for s in ('cover.json','lean/Tree.lean','lean/Net.lean','lean/Geometry.lean'):
    require(Path(s).read_bytes()==(base/s).read_bytes(),s)
for s in ('lean-toolchain','lakefile.toml','Logic.lean','Bound.lean','Match.lean'):
    shutil.copyfile('lean/'+s,build/s)
ver=run('version',['lean','--version'],build)
require(ver.startswith('Lean (version 4.36.0,'),"version")
os.environ['BUILD']=str(build)
os.environ['LEAN_PATH']=str(build)
whitelist={'propext','Classical.choice','Quot.sound'}
axioms={}
results={}
for m in modules:
    src=(build/(m+'.lean')).read_text()
    require(not re.search(r'\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|extern|implemented_by)\b',src),m+" forbidden")
    require(all(s in modules+['Init'] for s in re.findall(r'^import (\S+)',src,re.M)),"imports")
    log=run(m+'_build',['bash','single.sh','build',m])
    require('warning:' not in log and 'error:' not in log,"build log")
    for name,ax in re.findall(r"'Cut\.(\w+)' depends on axioms: \[([^\]]*)\]",log):
        allowed=ax.split(', ')
        require(set(allowed)<=whitelist,"nonstandard axioms")
        axioms[name]=allowed
    size=(build/(m+'.olean')).stat().st_size
    require(0<size<=2*1024*1024,"module size")
    require((build/'lake-manifest.json').stat().st_size>0,"no manifest")
    log=run(m+'_check',['bash','single.sh','check',m])
    require('replaying '+m in log and 'error' not in log.lower(),"checker")
    results[m]=dict(compile=True,checker=True,olean_bytes=size)
require(set(axioms)=={'residues','matrices','geometry16','geometry20','lossBound','refute','lower16','lower20','lower248','optimal'},"missing axiom reports")

# Five deliberately false propositions. One compiler invocation per mutation.
bad={
    'sign':'neg 0 1 = false',
    'spuriousStop':'verify net (.stop 0) (net 177) = true',
    'wrongPenalty':'loss net witness = 1',
    'short':'count model = 247',
    'missingTile':'checkIDs (witness.drop 1) = true',
    'row':'total ticks line ≤ 11',
}
for k,statement in bad.items():
    fn='Neg_'+k+'.lean'
    (build/fn).write_text('import Match\nopen Cut\nset_option maxRecDepth 8192\nset_option maxHeartbeats 3000000\nexample : '+statement+' := by decide +kernel\n')
    run('neg_'+k,['taskset','-c','0','lake','env','lean','-j1','-M960','-s','32768',fn],build,True)
require(json.loads(run('regression',[py,'-I','-B','-S','verify.py']))==forward,"changed input")
require(json.loads(run('reverseAgain',[py,'-I','-B','-S','cold.py']))==cold,"changed certificate")
r=dict(round="r08_codex",auto_submit=False,external_submit=False,cloud_jobs=0,
       kernel=dict(version="4.36.0",imports="Init only",modules=results,axioms=axioms,
                   checker="taskset -c 0 lake env leanchecker -v MODULE",memory_flag_mib=960,
                   sorry_count=0,native_decide_count=0),
       cpu=0,threads=1,protected_inputs=forward['frozen'],unchanged=True,
       exact_integer_regression=forward['matrices'],independent_reverse=True,
       projection=cold['blocks'],middle_coefficients=cold['intermediate_entries'],
       incidence=dict(regular=128,cliques=32,marks=16,fillers=160,penalty_rows=3,
                      path_proof=cold['proof'],witness_ids=cold['ids'],witness_loss=cold['loss']),
       negative=dict(forward=forward['rejections'],reverse=cold['rejections'],
                     certificate=cold['projection_rejections'],lean=list(bad)),
       total_rejections=forward['rejections']+cold['rejections']+cold['projection_rejections']+len(bad),
       scope="Paley II H36, r07 fixed pairing, complete outer butterflies, cancellation-free middle. Lean proves projected bound and attainment. DAG reduction and incidence translation are external.",
       gates=dict(lower=248,attained=248,outer=72),regenerated=True)
require(r["total_rejections"]>=3,"negative controls")
(base/'checked.json').write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n')

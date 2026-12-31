import os, sys, time, signal, resource, subprocess
from pathlib import Path

def bytes_used(pid):
    path=Path("/proc")/str(pid)
    try:
        pages=int((path/"statm").read_text().split()[1])
        children=set()
        for th in (path/"task").iterdir():
            try:
                children.update((th/"children").read_text().split())
            except (FileNotFoundError,ProcessLookupError):
                continue
        return pages*os.sysconf("SC_PAGE_SIZE")+sum(map(bytes_used,children))
    except (FileNotFoundError,ProcessLookupError):
        return 0

if os.sched_getaffinity(0)!={0} or os.nice(0)<10 or os.environ["OMP_NUM_THREADS"]!="1":
    raise SystemExit("need CPU 0 / nice 10 / one thread")
p=subprocess.Popen(sys.argv[1:],start_new_session=True)
high=0
try:
    while p.poll() is None:
        high=max(high,bytes_used(p.pid)//1024)
        if high>2200*1024: raise MemoryError("process tree RSS")
        time.sleep(.025)
finally:
    if p.poll() is None:
        os.killpg(p.pid,signal.SIGKILL)
        p.wait()
high=max(high,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
print("peak_kib",high,"exit",p.returncode,file=sys.stderr)
sys.exit(p.returncode)

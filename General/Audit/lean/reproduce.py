"""Replay a pinned project in a new directory. Needs Python 3.10+, git, Lean, Lake,
the pinned dependencies, and optional external checker binaries. See README.md."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess as sp, sys, tempfile
here=Path(__file__).resolve().parent
release='94a0cdf5e35540c0782745e3646acb527342f244'
bridge='f81908905fc185f77dd78cde8597858a9dbb9f5f'
def insist(a,why):
    if not a: raise RuntimeError(why)
def digest(b):return hashlib.sha256(b).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo',type=Path)
    p.add_argument('out',type=Path,help='New output directory')
    p.add_argument('--exporter',type=Path)
    p.add_argument('--nanoda',type=Path)
    p.add_argument('--lean4lean',type=Path)
    a=p.parse_args()
    insist(bool(a.exporter)==bool(a.nanoda),'Supply both exporter and Nanoda or neither.')
    repo=a.repo.resolve()
    gen=repo/'General'
    out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    def git(*args):return sp.check_output(['git','-C',str(repo),*args])
    def take(rev,name):return git('show',rev+':'+name)
    for name in ('lean-toolchain','lakefile.toml','lake-manifest.json'):
        insist(take(release,'General/'+name)==(gen/name).read_bytes(),name+' differs from release')
    env=os.environ.copy()
    def lake(*args):return sp.check_output(['lake','env',*args],cwd=gen,text=True).strip()
    path=lake('printenv','LEAN_PATH').split(os.pathsep)
    path=[str((gen/x).resolve()) for x in path if x and (gen/x).resolve()!=(gen/'.lake/build/lib/lean').resolve()]
    lean=Path(lake('lean','--print-prefix'))/'bin'/'lean'
    env['PATH']=str(lean.parent)+os.pathsep+env['PATH']
    with tempfile.TemporaryDirectory(prefix='proof-',dir=out) as tmp:
        wd=Path(tmp)
        env['LEAN_PATH']=os.pathsep.join([tmp]+path)
        def run(name,*args):
            result=sp.run([str(x) for x in args],cwd=wd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
            (out/(name+'.log')).write_text(result.stdout)
            print(name,'exit',result.returncode,flush=True)
            if result.returncode!=0:
                print(result.stdout[-1500:])
                raise SystemExit(1)
            return result.stdout
        version=run('version',lean,'--version')
        insist('version 4.26.0,' in version,'Lean version differs')
        manifest=take(release,'General/SHA256SUMS').decode().splitlines()
        for line in manifest:
            expected,name=line.split()
            data=take(release,'General/'+name)
            insist(digest(data)==expected,name+' hash mismatch')
            if name.endswith('.lean'):(wd/name).write_bytes(data)
        s=take(bridge,'General/Audit/Bridge.lean')
        insist(digest(s)=='629895ecded482c1765934c07746530219140cfdfb9cb08209f984ce840807b2','Bridge changed')
        (wd/'Bridge.lean').write_bytes(s)
        shutil.copy(here/'RankAudit.lean',wd)
        for name in ('check.py','witnesses.txt'):(wd/name).write_bytes(take(release,name))
        (out/'inputs.txt').write_text('Release '+release+'\nAudit '+bridge+'\n'+
            '\n'.join(digest(f.read_bytes())+'  '+f.name for f in sorted(wd.iterdir()))+'\n')
        run('order-seven',sys.executable,'-B','check.py')
        for m in ['Quartets','Inspect','Bridge','RankAudit']:
            log=run(m,lean,'-DwarningAsError=true','-t','0','-o',m+'.olean',m+'.lean')
            insist('sorryAx' not in log,'unexpected placeholder')
            if m=='Quartets':
                r=run('kernel',lean,'--run','Replay.lean','Quartets.olean')
                insist('PASS: kernel replay' in r,'missing replay receipt')
        if a.exporter:
            cfg=here/'checker.json'
            goals=json.loads(cfg.read_text())['pp_declars']
            data=wd/'claims.ndjson'
            with data.open('wb') as f:
                sp.run([str(a.exporter.resolve()),'RankAudit','--',*goals],cwd=wd,env=env,stdout=f,check=True)
            (out/'export.txt').write_text(digest(data.read_bytes())+'  claims.ndjson\n'+str(data.stat().st_size)+' bytes\n')
            listing=wd/'checked-statements.txt'
            listing.touch()
            ans=run('nanoda',a.nanoda.resolve(),cfg)
            insist('declarations with no errors' in ans and 'skipping' not in ans,ans)
            txt=listing.read_text()
            for g in goals:insist('theorem '+g+' ' in txt or 'theorem '+g+'.{' in txt,g+' missing')
            shutil.copy(listing,out)
            run('negative-control',sys.executable,here/'negative_control.py',a.nanoda.resolve(),cfg)
        if a.lean4lean:
            for m in ['Quartets','Bridge','RankAudit']:
                r=run('lean4lean-'+m,a.lean4lean.resolve(),'-v',m)
                insist('checked ' in r and 'declarations' in r,'incomplete alternate replay')
        print('All requested steps passed. External checks run:', 'Nanoda' if a.nanoda else '', 'Lean4Lean' if a.lean4lean else '')
if __name__=='__main__':main()

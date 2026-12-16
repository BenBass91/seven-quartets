"""Replace just the exported proof of RankAudit.rank33 with the type Nat.
Run inside a throwaway build directory. Never edits the original NDJSON."""
import json, sys, pathlib, subprocess
Path=pathlib.Path
src=Path('claims.ndjson')
bad=Path('invalid.ndjson')
cfg=json.loads(Path(sys.argv[2]).read_text())
cfg['export_file_path']=bad.name
cfg['pp_output_path']='control-print.txt'
Path('control-print.txt').write_bytes(b'')
Path('invalid.json').write_text(json.dumps(cfg))
names={0:''}
goal=nat=None
n=0
with src.open('rb') as f,bad.open('wb') as out:
    for line in f:
        if b'"in":' in line or b'"thm":' in line or (nat is None and b'"const":' in line):
            o=json.loads(line)
            if 'in' in o:
                x=o.get('str',o.get('num'))
                if x is not None:
                    names[o['in']]=(names.get(x['pre'],"?")+"."+str(x.get("str",x.get("i")))).strip('.')
                    if names[o['in']]=='RankAudit.rank33': goal=o['in']
            if 'const' in o and names.get(o['const']['name'])=='Nat' and nat is None:
                nat=o['ie']
            if 'thm' in o and o['thm']['name']==goal and goal is not None:
                if nat is None or nat>=o['thm']['value']: raise ValueError('bad control')
                print('Changed only RankAudit.rank33 proof from expression',o['thm']['value'],'to expression',nat,'(Nat)')
                o['thm']['value']=nat
                n+=1
                line=json.dumps(o,separators=(',',':')).encode()+b'\n'
        out.write(line)
if n!=1: raise ValueError('Expected one change')
r=subprocess.run([sys.argv[1],'invalid.json'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print('Control exit',r.returncode)
print(r.stdout[:1000])
if r.returncode==0 or r.returncode<0: raise SystemExit('Control did not fail as expected')
if 'assertion failed: self.def_eq(u, v)' not in r.stdout:
    raise SystemExit('Unexpected diagnostic. Inspect the checker output before interpreting this failure.')
print('PASS: negative control reached a failed definitional equality check.')

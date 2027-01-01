"""Verify unpacked source trees against GitHub's exact pinned Git tree objects."""
import hashlib, json, os, pathlib, subprocess,sys,concurrent.futures
p=pathlib.Path(sys.argv[1]).resolve()
def H(kind,x):
    return hashlib.sha1(kind+b' '+str(len(x)).encode()+b'\0'+x).digest()
def tree(d,root=False):
    out=[]
    for f in d.iterdir():
        if d==p/".lake/packages/proofwidgets/widget" and f.name in {"package-lock.json.hash"}:continue
        if root and (f.name in {'.lake','.git'} or d==p and f.name=='paths.json'):continue
        n=os.fsencode(f.name)
        if f.is_symlink():mode=b'120000';item=H(b'blob',os.fsencode(os.readlink(f)))
        elif f.is_dir():mode=b'40000';item=tree(f)
        else:mode=b'100755' if f.stat().st_mode&0o111 else b'100644';item=H(b'blob',f.read_bytes())
        out.append((n+(b'/' if mode==b'40000' else b''),mode+b' '+n+b'\0'+item))
    return H(b'tree',b''.join(v for k,v in sorted(out)))
def check(r):
    name=r['name'];repo=r['url'].removesuffix('.git').split('github.com/')[1]
    url='https://api.github.com/repos/'+repo+'/git/commits/'+r['rev']
    src=p if name=='mathlib' else p/'.lake/packages'/name
    got=tree(src,True).hex()
    obj=json.loads(subprocess.check_output(['curl','--retry','2','-fsSL',url]))
    assert obj['sha']==r['rev']
    return name,r['rev'],got,obj['tree']['sha'],got==obj['tree']['sha']
with concurrent.futures.ThreadPoolExecutor(4) as pool:
    results=list(pool.map(check,json.load(open('lake-manifest.json'))['packages']))
    for row in results: print(*row)
    assert all(row[-1] for row in results)

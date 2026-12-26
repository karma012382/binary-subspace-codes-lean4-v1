"""Integer replay and structural checks. No proof assistant is invoked."""
from pathlib import Path
from functools import lru_cache
import sys
import re
import hashlib
import ast

root = Path(__file__).resolve().parent
modules = ['Arithmetic', 'Linear', 'Certificates', 'Binary']
errors = []
checks = 0
systems = 0

def check(ok, label):
    global checks
    checks += 1
    if not ok:
        errors.append(label)

def lint(src, i):
    target = 'SubspaceBounds.' + modules[i]
    imports = re.findall(r'^import (.+)$', src, re.M)
    check(imports == (['SubspaceBounds.' + modules[i-1]] if i else []), target)
    check(not re.search(r'\b(axiom|sorry|admit|native_decide|unsafe|extern|opaque|implemented_by)\b', src), 'proof commands')
    stack = []
    for line in src.splitlines():
        word, _, tail = line.partition(' ')
        if word in ('section', 'namespace'):
            stack.append(tail)
        if word == 'end':
            check(bool(stack) and stack.pop() == tail, 'scope ' + line)
    check(not stack and 'namespace '+target in src, 'namespace')
    pairs = {'(':')', '[':']', '{':'}', '⟨':'⟩'}
    for c in re.sub(r'"[^"]*"', '', src):
        if c in pairs:
            stack.append(pairs[c])
        elif c in pairs.values() and (not stack or stack.pop() != c):
            check(False, 'delimiter ' + target)
            break
    check(not stack and src.count('"') % 2 == 0, 'balance ' + target)
    check(not re.search(r'(:=|=>|:= by|where)\s*\n(?=\S)',src), 'missing body')

def farkas(rows, weights):
    global systems
    systems += 1
    check(len(rows)==len(weights) and min(weights)>=0, 'multiplier')
    check(len(set(len(row) for row in rows))==1, 'arity')
    coeff = [sum(y*x for y,x in zip(weights,col)) for col in zip(*rows)]
    check(min(coeff[:-1]) >= 0 and coeff[-1] < 0, 'weighted contradiction')

def points(i):
    return (1 << i) - 1

@lru_cache(None)
def survives(z, r):
    if z == 0 or r == 1:
        return True
    return any(survives(h,r//2) for h in range(z%r,(z+1)//2,r))

def replay(flip):
    global systems
    for node in ast.walk(ast.parse(Path(__file__).read_bytes())):
        if isinstance(node, (ast.Div,ast.Constant)) and (isinstance(node,ast.Div) or isinstance(node.value,(float,complex))):
            # Paths also support the division operator. Use joinpath throughout.
            check(False, 'nonintegral operation')
    files = ['README.md','LICENSE','MANUSCRIPT.md','MANUSCRIPT.tex','SUMMARY_KO.md',
             'verify.py','bounds.tsv','lean-toolchain'] + ['SubspaceBounds/'+m+'.lean' for m in modules]
    manifest = root.joinpath('SHA256SUMS.txt').read_text('utf8')
    check(manifest == ''.join(hashlib.sha256(root.joinpath(p).read_bytes()).hexdigest()+'  '+p+'\n'
                             for p in sorted(files)), 'checksum list')
    sources = [root.joinpath('SubspaceBounds',m+'.lean').read_text('utf8') for m in modules]
    for i,s in enumerate(sources):
        lint(s,i)
    cert,proof = sources[2:]
    lines = root.joinpath('bounds.tsv').read_text('utf8').splitlines()
    check(lines[0]=='n\td\tk\tbound\tcap\tdeficit\tmethod' and len(lines)==25, 'table')
    known = {}
    keys = []
    for row in lines[1:]:
        *nums,h = row.split('\t')
        n,d,k,b,a,z = map(int,nums)
        key = f'c{n}d{d}k{k}'
        keys.append(key)
        check((n,d,k) not in known and 0<d<=2*k<=n and d%2==0, key)
        v = points(k)
        check(points(n)*a-v*(b+1)==z+(flip if not known else 0), key+' mass')
        parent = (n-1,d,k-1)
        if parent in known:
            check(h in ('lengthCut','shorten') and known[parent]==a, key+' parent')
        else:
            check(h in ('moments','cubic') and d==2*k-2 and (v-1)*a==points(n)-1, key+' packing')
        known[n,d,k] = b
        formula = f'{h} {n} {k} {a} {b}'
        if h=='cubic':
            formula='cubic 4974'
            check((n,d,k,z,b)==(10,6,4,54,4974), 'cubic data')
            check(all(w*(w-24)*(w-32)>=0 for w in range(0,55,8)), 'cubic gaps')
            check(all(14*(3*q-108)>50*q-3240 for q in range(54,163)), 'cubic moments')
            farkas([(1,0,162),(7,-1,252),(-25,3,-1620)],[4,3,1])
        elif h=='moments':
            check(z>=v, 'maximum range')
            for m in range(1,z//v+1):
                u = (v-1)*m
                t = (z+m)%(v+1)
                g = t*(v+1-t)
                farkas([(1,m,0,0,(m+1)*z),(0,-m,-1,0,-z-(m-1)*u),
                        (-1,0,2,1,-m*m-u),(0,0,0,-1,-g)],[1,1,1,1])
                check(m*(z-v*m)<g, 'variance')
        elif h=='lengthCut':
            r = 1 << (k-1)
            check(z>0 and not survives(z,r), 'section recursion')
            w = 0
            for i in range(k-1):
                bit = 1 << i
                w += (((z-w)//bit)%2)*(v+1-bit)
            check(w>z and (w-z)%r==0, 'residue')
            farkas([(v,r,points(n)*a-w),(-1,0,-b-1)],[1,v])
        elif h=='shorten':
            farkas([(v,points(n)*a),(-1,-b-1)],[1,v])
        else:
            check(False,'method')
        c = z//v if h=='moments' else 1
        rhs = formula if h=='moments' else '['+formula+']'
        check(f'def {key} : List Cert := {rhs}\n' in cert, key+' data')
        check(f'theorem {key}_check : (accepted {key} && Nat.beq {key}.length {c}) = true := by decide +kernel' in cert, key+' count')
        check(f'theorem {key}_excluded : ¬ possible {key} := sound _ (band_left {key}_check)' in cert, key+' soundness')
        block = proof.split('theorem '+key+'_bound ',1)[-1].split('\ntheorem ',1)[0]
        check(key+'_excluded' in block, key+' exclusion')
        block = proof.split(f'theorem upper_{key} : Upper {n} {d} {k} {b} := by\n')[-1].split('\ntheorem ',1)[0]
        check(key+'_bound' in block and re.findall(r'previous upper_(\w+)',block)==
              ([f'c{n-1}d{d}k{k-1}'] if parent in known else []), key+' link')
        check(f'theorem binary_{key} : BinaryBound {n} {d} {k} {b} rfl := concrete upper_{key} rfl\n#print axioms binary_{key}\n' in proof, key+' conclusion')
    check(re.findall(r'^theorem binary_(\w+)',proof,re.M)==keys, 'conclusion set')
    check(re.findall(r'^def (c\d+\w*) : List Cert',cert,re.M)==keys, 'certificate set')
    check(len(known)==24 and list(known)==sorted(known), 'unique ordered keys')

if __name__=='__main__':
    try:
        check(sys.argv[1:] in ([],['--force-fail']), 'arguments')
        replay(int('--force-fail' in sys.argv))
    except Exception as exc:
        errors.append(str(exc))
    print('systems',systems,'checks',checks,'FloatOps=0 BAD='+str(len(errors)),errors)
    sys.exit(int(bool(errors)))

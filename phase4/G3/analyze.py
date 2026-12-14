import re,collections,glob,sys
rows=collections.defaultdict(list)
for f in ['expB_K3.txt','exp_K45.txt','exp_big.txt']:
    for l in open(f):
        m=re.search(r'K=(\d) H=(\d+) set=(\S+) seed=(\d) random=([0-9.]+) :: .*np=(\d+) bits=[0-9.]+ \(([0-9.]+)H\).*uncovered_final=\d+ \(([0-9.]+)\)',l)
        if m:
            K,H,S,seed,rnd,np_,bH,fin=m.groups(); rows[(int(K),int(H),S)].append((float(fin),float(rnd),int(np_),float(bH)))
out=[]
for K in [3,4,5]:
  out.append(f"\n### K = {K}\n\n| H | Y/H | θ | clique primes | bits/H | clique uncovered (best) | clique random | baseline uncovered (same bits) | clique/baseline |\n|---|---|---|---|---|---|---|---|---|")
  for c in [4,8,16,32]:
    for th in [35,50]:
      for H in [36,48,60,72,90,108,120,150,180]:
        n=f"F_H{H}_c{c}_t{th}"; a=rows.get((K,H,n)); b=rows.get((K,H,'B_'+n))
        if not a or not b: continue
        ao=min(x[0] for x in a); bo=min(x[0] for x in b); ar=sum(x[1] for x in a)/len(a)
        out.append(f"| {H} | {c} | 0.{th} | {a[0][2]} | {a[0][3]:.1f} | {ao:.4f} | {ar:.4f} | {bo:.4f} | {ao/bo:.3f} |")
print('\n'.join(out))

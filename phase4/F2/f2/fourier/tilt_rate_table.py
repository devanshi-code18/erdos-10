import math, json
from l1 import l1, tilt
out={}
for i in range(50,81):
    q=i/100
    r=(math.log2(l1(tilt(q),18))-math.log2(l1(tilt(q),14)))/4
    out[q]=r
json.dump(out,open('tilt_rates.json','w'))
print({k:round(v,4) for k,v in out.items()})

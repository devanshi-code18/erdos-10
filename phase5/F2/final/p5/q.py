import os,subprocess,re,urllib.parse,sys
def api(params):
    url="https://export.arxiv.org/api/query?"+urllib.parse.urlencode(params)
    cmd=["curl","-sSL","-m","90",url]
    t=subprocess.run(cmd,capture_output=True,text=True).stdout
    out=[]
    for e in t.split("<entry>")[1:]:
        g=lambda k: re.sub(r"\s+"," ",re.search("<"+k+">(.*?)</"+k+">",e,re.S).group(1)).strip()
        au=", ".join(re.findall(r"<name>(.*?)</name>",e))
        out.append((re.search("<id>(.*?)</id>",e).group(1),g("title"),au,g("published")[:10],g("summary")))
    return out
mode=sys.argv[1]; arg=sys.argv[2]; n=int(sys.argv[3]) if len(sys.argv)>3 else 10; L=int(sys.argv[4]) if len(sys.argv)>4 else 500
res=api({"id_list":arg,"max_results":"40"}) if mode=="id" else api({"search_query":arg,"max_results":str(n),"sortBy":"submittedDate","sortOrder":"descending"})
for i,t,a,d,s in res:
    print("##",i,"|",t,"|",a,"|",d); print(s[:L]); print()

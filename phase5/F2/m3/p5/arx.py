#!/usr/bin/env python3
# usage: arx.py "<search_query>" [max] (arXiv API, prints id | title | abstract)
import os, re, subprocess, sys, urllib.parse
q = sys.argv[1]; m = sys.argv[2] if len(sys.argv) > 2 else "10"
url = "https://export.arxiv.org/api/query?" + urllib.parse.urlencode({"search_query": q, "max_results": m})
cmd = ["curl", "-sSL", "-m", "90", url]
t = subprocess.run(cmd, capture_output=True, text=True).stdout
n = int(sys.argv[3]) if len(sys.argv) > 3 else 600
for e in t.split("<entry>")[1:]:
    g = lambda k: re.sub(r"\s+", " ", re.search("<" + k + ">(.*?)</" + k + ">", e, re.S).group(1)).strip()
    i = re.search("<id>(.*?)</id>", e).group(1)
    print("##", i, "|", g("title")); print(g("summary")[:n]); print()

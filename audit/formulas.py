#!/usr/bin/env python3
"""Whether an edit of wording left the formulas and code names of the specifications as they are:
prints, for each, how the sequence of `$…$` and code spans differs from that on `develop`. A report,
not a gate: an intended change of a formula shows up here too."""
import re,subprocess,difflib,sys
base="develop"
def toks(t):
    t=re.sub(r"```.*?```",lambda m:"`"+m[0].strip("`").replace("`","")+"`",t,flags=re.S)
    r=re.findall(r"\$\$.*?\$\$|\$[^$\n]+\$|`[^`\n]+`",t,flags=re.S)
    return [x for x in r if not re.fullmatch(r"`[\w/.-]*\.md`",x)]
for f in sys.argv[1:] or "overview foundations execution distributed specialized cem core sel example-system".split():
    a=toks(subprocess.run(["git","show",f"{base}:spec/{f}.md"],capture_output=True,text=True).stdout); b=toks(open(f"spec/{f}.md").read())
    d=[x for x in difflib.unified_diff(a,b,lineterm="",n=0) if x[0] in "+-" and x[:3] not in("+++","---")]
    print(f,len(a),len(b),"diff",len(d)); print("\n".join("   "+x[:150] for x in d[:14]))

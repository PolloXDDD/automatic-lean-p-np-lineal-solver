import json, pathlib, re, subprocess, time, os
root = pathlib.Path("search-progress")
root.mkdir(exist_ok=True)
checkpoint = root / "checkpoint.json"
state = json.loads(checkpoint.read_text()) if checkpoint.exists() else {"round": 0, "proved": False}
source = pathlib.Path("lean solver/MUMUP_Search_Final.lean").read_text()
def publish():
    checkpoint.write_text(json.dumps(state, indent=2)+"\n")
    subprocess.run(["git","add","search-progress"],check=True)
    if subprocess.run(["git","diff","--cached","--quiet"]).returncode:
        subprocess.run(["git","commit","-m","Record MUMUP search progress"],check=True)
        subprocess.run(["git","push","origin","HEAD:main"],check=True)
deadline = time.monotonic()+2400
while not state["proved"] and time.monotonic()<deadline:
    n=state["round"]+1
    depth=6+n
    width=64*n
    candidate=re.sub(r"mumup_search 6 64",f"mumup_search {depth} {width}",source)
    pathlib.Path("Attempt.lean").write_text(candidate)
    state["active"]={"round":n,"depth":depth,"width":width}
    publish()
    try:
        p=subprocess.run(["lake","env","lean","Attempt.lean"],capture_output=True,text=True,timeout=180)
        log=p.stdout+p.stderr
        valid=p.returncode==0 and "sorryAx" not in log and re.search(r"'MUMUP_theorem' (depends on axioms: \\[.*?\\]|does not depend on any axioms)",log)
        if valid:
            pathlib.Path(root/"Proof.lean").write_text(candidate)
            state["proved"]=True
        state["status"]="proved" if valid else "no verified proof"
    except subprocess.TimeoutExpired as e:
        log="Round timed out; search frontier not serialized."
        state["status"]="timeout"
    (root/"latest.log").write_text(log)
    state["round"]=n
    publish()

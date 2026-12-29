"""Recompute proof-term reachability in OrderFour and show a shortest path."""
import argparse
from collections import deque
import json
import re
import subprocess
import sys

from tools import BUILD, EXE, HERE, ROOT, environment, project_paths, require, toolchain


def parse(text):
    modules, edges = {}, {}
    for line in text.splitlines():
        mod, name, *refs = line.split("\t")
        require(mod.startswith("OrderFour.") and name and name not in edges, "Bad trace line")
        modules[name], edges[name] = mod, sorted(set(refs))
    require(all(k in edges for refs in edges.values() for k in refs), "Trace has missing references")
    return modules, edges


def walk(edges, first):
    require(first in edges, "Unknown source: " + first)
    prev, queue = {first: None}, deque([first])
    while queue:
        source = queue.popleft()
        for name in edges[source]:
            if name not in prev:
                prev[name] = source
                queue.append(name)
    return prev


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", default="OrderFour.Paper.full")
    ap.add_argument("--to", help="Display one shortest path to a library declaration")
    args = ap.parse_args()
    public = set(re.findall(r"(?m)^#print axioms ([\w.']+)$", (ROOT / "Audit.lean").read_text(encoding="utf8")))
    bins = toolchain(BUILD)
    output = subprocess.check_output([bins / ("lean" + EXE), "-DwarningAsError=true", HERE / "Trace.lean"],
                                     env=environment(bins, project_paths(True)), cwd=ROOT, encoding="utf8")
    modules, edges = parse(output)

    def counts(nodes):
        return dict(names=len(nodes), modules=len({modules[n] for n in nodes}), public=len(nodes.keys() & public))

    expected = json.loads((HERE / "results" / "reachability.json").read_text(encoding="utf8"))
    current = {name: counts(walk(edges, name)) for name in expected["roots"]}
    print(json.dumps(current, indent=2))
    require(current == expected["roots"] and counts(edges) == expected["union"] and
            sum(map(len, edges.values())) == expected["connections"], "Reachability counts changed")
    reach = walk(edges, "OrderFour.Paper.full")
    require("OrderFour.Process.diagrams" in reach and
            not ({"OrderFour.Paper.conditional", "OrderFour.Paper.Remaining", "OrderFour.Paper.outer"} & reach.keys()),
            "Unexpected dependency on a weaker statement or missing construction")
    if args.to:
        prev = walk(edges, args.root)
        require(args.to in prev, "No dependency path to " + args.to)
        chain, node = [], args.to
        while node is not None:
            chain.append(node)
            node = prev[node]
        print(" -> ".join(reversed(chain)))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        print("Trace failed:", exc, file=sys.stderr)
        sys.exit(1)

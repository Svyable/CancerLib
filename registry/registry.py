# SPDX-License-Identifier: 0BSD
"""Offline reference registry. No ingestion of candidate files or remote data."""
import argparse
from decimal import Decimal
import csv
import hashlib
import json
import re
from pathlib import Path

RELEASE = Path(__file__).resolve().parent / "releases" / "2027-01-01"
FILES = ("records.csv", "source.json", "evidence.csv")
FIELDS = "id,kind,outcome,pmid,locator,stage,control_pct,comparison_pct,hr,p"
STUDY = dict(attribution="André et al., MOSAIC, PMID 26527776", population="colon cancer",
             endpoint="10-year overall survival", control="LV5FU2", comparison="FOLFOX4",
             scope="published arm comparison, no single-agent inference")
PIN = "625da834f5cb1ed05865f83b70db9dc6afa10040508175759f77c655dc0f26ef"


def require(ok):
    if not ok:
        raise ValueError("Invalid public release. Review against the approved snapshot offline.")


def normalize(name):
    return " ".join(name.casefold().split())


def validate(rows, evidence):
    require(len(rows) == 82)
    index = {}
    for number, row in enumerate(rows, 1):
        require(set(row) == {"id", "brand", "generic"})
        require(row["id"] == f"CL82-{number:03d}")
        for key in ("id", "brand", "generic"):
            name = row[key]
            require(isinstance(name, str) and re.fullmatch(r"[A-Za-z0-9-]+(?: [A-Za-z0-9-]+)*", name))
            token = normalize(name)
            require(token not in index)
            index[token] = row
    seen = set()
    for event in evidence:
        require(set(event) == set(FIELDS.split(",")))
        require(event["id"] == "CL82-029" and rows[28]["generic"] == "Oxaliplatin")
        require(event["kind"] == "trial-comparison")
        require(event["outcome"] in ("positive", "negative", "inconclusive", "failed"))
        require(event["pmid"] == "26527776" and event["locator"] == "abstract-1")
        require(event["stage"] in ("II", "III"))
        for field in ("control_pct", "comparison_pct", "hr", "p"):
            require(re.fullmatch(r"[0-9]+[.][0-9]+", event[field] or ""))
        require(all(Decimal(event[f]) <= 100 for f in ("control_pct", "comparison_pct")))
        require(Decimal(event["p"]) <= 1 and Decimal(event["hr"]) > 0)
        key = (event["id"], event["pmid"], event["locator"], event["stage"])
        require(key not in seen)
        seen.add(key)
    return index


def read_csv(path, fields):
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream, strict=True)
        require(reader.fieldnames == fields.split(","))
        return list(reader)


def load(folder=RELEASE):
    require(not folder.is_symlink() and set(p.name for p in folder.iterdir()) == set(FILES))
    digest = hashlib.sha256()
    for filename in FILES:
        path = folder / filename
        require(path.is_file() and not path.is_symlink())
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    require(digest.hexdigest() == PIN)
    rows = read_csv(folder / FILES[0], "id,brand,generic")
    source = json.loads((folder / FILES[1]).read_text(encoding="utf-8"))
    evidence = read_csv(folder / FILES[2], FIELDS)
    return rows, source, evidence, validate(rows, evidence)


def score(rows, resolve):
    # Each brand is queried once. Wrong matches and abstentions are distinct.
    correct = wrong = abstained = 0
    for row in rows:
        result = resolve(row["brand"])
        if result is None:
            abstained += 1
        elif result == row["id"]:
            correct += 1
        else:
            wrong += 1
    return dict(correct=correct, wrong=wrong, abstained=abstained, total=len(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lookup", help="public name or registry ID only")
    args = parser.parse_args()
    rows, source, evidence, index = load()
    if args.lookup is not None:
        row = index.get(normalize(args.lookup))
        if row is None:
            raise SystemExit("No exact public match")
        result = dict(record=row, source=source,
                      evidence=[e for e in evidence if e["id"] == row["id"]])
        if result["evidence"]:
            result["study"] = STUDY
    else:
        generic = {normalize(r["generic"]): r["id"] for r in rows}
        shifts = {e["stage"]: str(Decimal(e["comparison_pct"]) - Decimal(e["control_pct"]))
                  for e in evidence}
        result = dict(study=STUDY, differences_percentage_points=shifts, release=RELEASE.name, digest=PIN, evidence_events=len(evidence),
                      generic_only=score(rows, lambda q: generic.get(normalize(q))),
                      alias_lookup=score(rows, lambda q: index[normalize(q)]["id"]))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

<!-- SPDX-License-Identifier: CC0-1.0 -->
# CancerLib 82 · Open molecular registry

[82 public records](releases/2027-01-01/records.csv) · [Evidence](releases/2027-01-01/evidence.csv) · [Provenance](releases/2027-01-01/source.json) · [Draft charter](../docs/founding-charter.md)

This first release covers public names and published aggregate evidence.
It contains zero candidate disclosures and no structures. IDs describe
named products or formulations. They imply neither 82 distinct molecular
structures nor membership in any discovery program.

## Reproduce offline

Run from the repository root with Python 3.9 or newer. No installation required.

```sh
python3 registry/registry.py
python3 registry/registry.py --lookup CL82-029
python3 registry/registry.py --lookup "Doxorubicin Hydrochloride Liposome"
python3 -B -m unittest discover -s registry -v
```

Use only public lookup terms. Shell history can persist. An unknown name
returns a nonzero exit without suggesting a substitute.

## Benchmark A · Resolve identities

We selected 82 entries from the [National Cancer Institute A–Z index](https://www.cancer.gov/about-cancer/treatment/drugs/cancer-drugs)
on 1 January 2027. Each brand has a parenthesized generic name and a separate
matching generic entry linking to the same NCI summary. This is a curated
convenience sample. The spelling in each row locates both source entries.
We normalized whitespace and retained salts and formulation qualifiers.
Stable IDs follow the original release order. Never recycle or renumber them.

For each brand, return one ID or abstain. Compare resolvers with
`score(rows, resolve)`, where resolve receives only a brand and returns an
ID or None. Count wrong answers separately from abstentions. Matching ignores
case and repeated whitespace only. The generic-only baseline abstains 82 times.
The reference dictionary resolves all 82 using the supplied answers.
This is an in-sample integrity test with no claim about unseen names or
biological performance. CL82-001 and CL82-027 must remain separate.

## Benchmark B · Preserve study context

[André et al., MOSAIC, JCO 2015, PMID 26527776](https://pubmed.ncbi.nlm.nih.gov/26527776/)
reports 10-year overall survival in colon cancer. For CL82-029, subtract
the LV5FU2 percentage from the FOLFOX4 percentage using decimal arithmetic.

| Stage | LV5FU2 | FOLFOX4 | Difference (points) | Reported HR | Reported P | Registry interpretation |
|---|---:|---:|---:|---:|---:|---|
| II | 79.5% | 78.4% | −1.1 | 1.00 | 0.980 | Inconclusive |
| III | 59.0% | 67.1% | +8.1 | 0.80 | 0.016 | Positive |

Both rows come from the first Results paragraph of the same abstract
(`abstract-1`). They are not independent replications. Labels summarize
evidence for improvement within the reported comparison. The stage II
finding does not establish equivalence. No interaction test or single-agent
effect is inferred. The hazard ratios and P values are transcribed, not
recomputed. Only the arithmetic is **COMPUTATIONAL**. No Lean proof or
experimental validation by CancerLib is claimed.

The release-specific ledger keys each comparison by ID, PMID, locator
and stage. Outcomes allow positive, negative, inconclusive and failed.
A missing row means uncurated. Future studies require their own population,
comparator, endpoint, units, time horizon and reviewer-checked source.
Keep predictions, published observations and replication reports distinct.

## Release procedure

1. Keep unapproved submissions outside this repository, including branches,
   forks, issues, PRs, CI, logs and attachments. Never post private names,
   structures, fingerprints, hashes, identifiers or crosswalks. No private
   intake endpoint is provided. CI runs after publication and cannot prevent leaks.
2. For previously private discoveries, obtain written rights-holder clearance,
   collaborator consent and IP counsel review of the exact proposed disclosure.
   Keep signed documents private. Require separate scientific and rights approval.
   Check redistribution terms for each field. Omit anything uncertain.
3. Publish only approved fields with attribution, release date, permitted reuse,
   public clearance reference and evidence limits. Use CC0 only where authorized.
   Link externally for third-party material instead of relicensing it. A future
   structure release requires a separately reviewed schema. This version accepts
   no structure field. No patient-level data belongs here.
4. Add a new dated snapshot and tests, retain the original, document changes and
   cite the exact commit. For corrections, link old and new IDs and explain the
   change. Archive the release independently before claiming long-term retention.
   The loader checks the SHA-256 of the concatenated binary SHA-256 digests of
   records.csv, source.json and evidence.csv in that order. This detects changed
   files against the pinned code. A branch alone is mutable.

Original registry metadata is CC0 under the repository dedication.
Third-party content remains subject to its own terms. Python code uses 0BSD.

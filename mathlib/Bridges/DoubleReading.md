# Double reading of tumour sizes, with a third reader only where two disagree

Trials often have two readers measure each lesion and ask a third where they disagree. `DoubleReading.lean` says what this guarantees, when it is the cheapest way to get that guarantee, and when it is not enough. Prepared with Claude assistance.

It uses `WaveLib.Recovery.Repeat`. CancerLib's default build gets no new dependency.

## Statement

A good measurement is within ε of the true diameter. A mistake, such as measuring another lesion, may give anything, and nothing says which measurement it is. Two readers disagree when they differ by more than 2ε. Two who agree are reported by their mean. Otherwise a third measures too, and the middle one of the three is reported.

* `protocol_right`. With at most one mistake per lesion, every report is within 2ε. A lesion takes two readings, and a third only if there was a mistake. Where a third was asked, the report is within ε.
* `protocol_best`. **No other way of reading needs less**, however clever, for any finite guarantee and whichever lesions have a mistake.
* `three_readers_always`. **For anything better than 2ε the saving is gone**: three readings of every lesion, even when nobody makes a mistake and all agree.
* `isLeast_readings`, `isLeast_readings_tight`. With at most one mistake on the whole scan, m lesions take exactly 2m + 1 readings for 2ε, and 3m for ε.
* `nearest_to_third`, `nearest_to_third_sharp`. Often the third reader only chooses one of the first two. If that is the one closer to the third reader's own measurement, the error can be 3ε. The middle of the three keeps it within ε.
* `partial_response_of_reports`. When the reported sums at two visits prove that the true sum fell by at least 30 percent.

## Worked example

Five lesions, good measurements within 2 mm, at most one mistake on the scan. Eleven readings are enough, and needed, to know each diameter within 4 mm. Fifteen are needed to know each within 2 mm.

One lesion is 20 mm. The first reader gives 26, a mistake, and the second 18. They differ by 8 mm, more than 4, so a third reader measures 22. The middle one is 22, within 2 mm. The third is equally far from both, so a choice between 26 and 18 could fall on 26, which is off by 6 mm.

Two readers who agree can still both be reported wrongly by up to 4 mm: with 24 and 20 mm the true size may be 18 or 26, if one of the two is a mistake. Only a third reading could tell.

## Limits

* These are statements about a model with worst-case errors. They are not clinical evidence or advice, and the example's numbers are made up.
* ε is a number that the user assumes. Real reading errors are random, and differ between lesions and readers.
* At most one mistake per lesion is an assumption as well. Two readers who make the same mistake agree, and nothing here detects that.
* Trials often let the third reader judge the whole patient, and not one lesion. That is a different rule.

## Sources

On the practice see J. Belton et al. (2003), https://pubmed.ncbi.nlm.nih.gov/12662953/, and D. Raunig et al. (2021), https://pubmed.ncbi.nlm.nih.gov/34244987/. Voting among copies with faults, and stopping early, are old; for measurements with a tolerance see K. Marzullo (1990). `WaveLib/Recovery/Repeat.lean` names the sources. We did not find the exact counts for this reading rule in our search; that is not a claim that they are new.

## Reproduction

```sh
python3 -I mathlib/Bridges/check-double.py
git clone https://github.com/Svyable/WaveLib .wavelib
cd .wavelib
git checkout 427e22b756d1935ea8549e0308f5fc3627da861a
lake update
lake exe cache get
lake build +WaveLib.Recovery.Repeat
lake env bash ../mathlib/Bridges/check-double.sh ../mathlib
```

The script compiles the bridge with warnings as errors, withdraws each of three donor theorems and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks twelve statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel.

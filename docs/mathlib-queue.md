# Mathlib constructions to review

The [second queue](../mathlib-gap/constructions.tsv) includes every public data
declaration in this scan without a reference traced from the Leanify model.
It keeps earlier decisions, including intentional skips, available for review.

| Inventory | Scanned | Model reference | No model reference |
| --- | ---: | ---: | ---: |
| First inventory | 58592 | 34276 | 24316 |
| Additional data constructors | 1959 | 1899 | 60 |
| Total | 60551 | 36175 | 24376 |

The [constructor checklist](../mathlib-gap/constructors.tsv) retains all
1959 constructors. A parent type can be available even when its
constructor has no independent reading. The last column tracks statement evidence.

| Constructor status | Verified statement | No statement found |
| --- | ---: | ---: |
| Model reference | 1841 | 58 |
| No model reference | 0 | 60 |

Of the constructors without a model reference, 60 have
[review notes](../mathlib-gap/constructor-reviews.tsv) explaining why they
do not need a separate reading. They remain in the queue and receive no coverage credit.

| Queue group | Rows |
| --- | ---: |
| glossary | 113 |
| constructor | 58 |
| skip | 8181 |
| done | 656 |
| instance-related | 11682 |
| generated | 3620 |
| metaprogram | 32 |
| unsafe | 34 |

## How to read the queue

Each row names one declaration. Several declarations can express the same mathematics.
A model reference shows that Leanify uses the declaration. Only a verified article
claim supplies certification evidence. Missing a reference can mean that the author
can express the construction using simpler terms or another equivalent declaration.

The first inventory includes definitions, structures, classes, inductive types and
opaque declarations in the mathematical folders. This queue also checks public data
constructors separately from their parent types. It excludes proof constructors,
theorems, private declarations, auxiliary recursors and deprecated names under the
same rules as the [inventory](../mathlib-gap/README.md).

The first ledger omits instance-related entries, including class parents. They
are retained here. The glossary group records correspondences documented in prose
without a traced model reference. Technical rows remain visible but have low priority.
The decision column preserves the original status. See the [ledger](../mathlib-gap/ledger.tsv)
for the notes. Unexplained skips have no note.

The rank puts curated entries first, then groups in the order above. Within each
group it favors declarations mentioned by more Mathlib signatures, breaking ties by name.

## Verified statements

The supplied statement scan found [witnesses](../mathlib-gap/witnesses.tsv) for 22526 names.
The [evidence queue](../mathlib-gap/unwitnessed.tsv) lists all 38025 names
without a witness in that scan, including declarations already used by the model.
Of those, 24356 also lack a model reference. The remaining 13669
have a model reference and need an example or further investigation.
Missing evidence is relative to the articles scanned and their built artifacts.
The article and claim columns identify a sample verified statement by its zero-based index.
See the [statement scanner](../scripts/mathlib_evidence/README.md) for limitations.

The scan read 16418 verified claims across 4548
of 10256 candidate articles and skipped 5708.
These figures describe the available build at the time of the scan.

Regenerate after running `python scripts/mathlib_gap.py` with
`python scripts/mathlib_queue.py`. Use `--reuse` for the same cached inventory.

To include verified statements, follow the [scan instructions](../scripts/mathlib_evidence/README.md)
and append `--evidence .mathlib-gap/evidence/statement-frontier.tsv`.

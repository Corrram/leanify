import GapBicategoryComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicategoryComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicategoryComparisons "article.tex" using GapBicategoryComparisons.Proofs

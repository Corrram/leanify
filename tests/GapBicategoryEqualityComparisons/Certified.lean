import GapBicategoryEqualityComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicategoryEqualityComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicategoryEqualityComparisons "article.tex" using GapBicategoryEqualityComparisons.Proofs

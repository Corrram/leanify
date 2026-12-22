import GapGroupDerivedComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGroupDerivedComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGroupDerivedComparisons "article.tex" using GapGroupDerivedComparisons.Proofs

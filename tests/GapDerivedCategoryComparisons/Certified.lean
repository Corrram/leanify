import GapDerivedCategoryComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDerivedCategoryComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDerivedCategoryComparisons "article.tex" using GapDerivedCategoryComparisons.Proofs

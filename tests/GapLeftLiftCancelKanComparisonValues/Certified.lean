import GapLeftLiftCancelKanComparisonValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftLiftCancelKanComparisonValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftLiftCancelKanComparisonValues "article.tex" using GapLeftLiftCancelKanComparisonValues.Proofs

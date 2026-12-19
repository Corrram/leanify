import GapRightWhiskerCompositeComparisonValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightWhiskerCompositeComparisonValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightWhiskerCompositeComparisonValues "article.tex" using GapRightWhiskerCompositeComparisonValues.Proofs

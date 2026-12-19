import GapLeftWhiskerCompositeComparisonValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftWhiskerCompositeComparisonValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftWhiskerCompositeComparisonValues "article.tex" using GapLeftWhiskerCompositeComparisonValues.Proofs

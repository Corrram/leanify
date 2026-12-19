import GapStructuredPreProjectionComparisonValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStructuredPreProjectionComparisonValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStructuredPreProjectionComparisonValues "article.tex" using GapStructuredPreProjectionComparisonValues.Proofs

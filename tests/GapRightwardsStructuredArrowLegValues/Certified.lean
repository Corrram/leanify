import GapRightwardsStructuredArrowLegValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightwardsStructuredArrowLegValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightwardsStructuredArrowLegValues "article.tex" using GapRightwardsStructuredArrowLegValues.Proofs

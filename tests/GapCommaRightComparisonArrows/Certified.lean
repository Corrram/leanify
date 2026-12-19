import GapCommaRightComparisonArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommaRightComparisonArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommaRightComparisonArrows "article.tex" using GapCommaRightComparisonArrows.Proofs

import GapSquareCornerEvaluationValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSquareCornerEvaluationValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSquareCornerEvaluationValues "article.tex" using GapSquareCornerEvaluationValues.Proofs

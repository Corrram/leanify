import GapOppositeTensorLeftMopEvaluationValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOppositeTensorLeftMopEvaluationValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOppositeTensorLeftMopEvaluationValues "article.tex" using GapOppositeTensorLeftMopEvaluationValues.Proofs

import GapGradedSingleEvaluationValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGradedSingleEvaluationValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGradedSingleEvaluationValues "article.tex" using GapGradedSingleEvaluationValues.Proofs

import GapSheafSectionEvaluationValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSheafSectionEvaluationValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSheafSectionEvaluationValues "article.tex" using GapSheafSectionEvaluationValues.Proofs

import GapPointComapEvaluations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPointComapEvaluations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPointComapEvaluations "article.tex" using GapPointComapEvaluations.Proofs

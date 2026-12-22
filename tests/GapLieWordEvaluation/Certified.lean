import GapLieWordEvaluation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLieWordEvaluation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLieWordEvaluation "article.tex" using GapLieWordEvaluation.Proofs

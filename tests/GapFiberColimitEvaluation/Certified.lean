import GapFiberColimitEvaluation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiberColimitEvaluation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiberColimitEvaluation "article.tex" using GapFiberColimitEvaluation.Proofs

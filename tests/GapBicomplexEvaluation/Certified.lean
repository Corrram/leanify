import GapBicomplexEvaluation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicomplexEvaluation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicomplexEvaluation "article.tex" using GapBicomplexEvaluation.Proofs

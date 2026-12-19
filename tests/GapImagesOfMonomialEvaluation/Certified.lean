import GapImagesOfMonomialEvaluation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfMonomialEvaluation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfMonomialEvaluation "article.tex" using GapImagesOfMonomialEvaluation.Proofs

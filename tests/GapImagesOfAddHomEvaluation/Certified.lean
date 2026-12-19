import GapImagesOfAddHomEvaluation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfAddHomEvaluation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfAddHomEvaluation "article.tex" using GapImagesOfAddHomEvaluation.Proofs

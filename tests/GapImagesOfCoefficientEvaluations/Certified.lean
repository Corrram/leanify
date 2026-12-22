import GapImagesOfCoefficientEvaluations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfCoefficientEvaluations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfCoefficientEvaluations "article.tex" using GapImagesOfCoefficientEvaluations.Proofs

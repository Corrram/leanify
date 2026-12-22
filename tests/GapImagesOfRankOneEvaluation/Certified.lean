import GapImagesOfRankOneEvaluation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfRankOneEvaluation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfRankOneEvaluation "article.tex" using GapImagesOfRankOneEvaluation.Proofs

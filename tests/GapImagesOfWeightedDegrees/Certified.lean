import GapImagesOfWeightedDegrees.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfWeightedDegrees.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfWeightedDegrees "article.tex" using GapImagesOfWeightedDegrees.Proofs

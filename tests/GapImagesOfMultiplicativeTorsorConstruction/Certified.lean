import GapImagesOfMultiplicativeTorsorConstruction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfMultiplicativeTorsorConstruction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfMultiplicativeTorsorConstruction "article.tex" using GapImagesOfMultiplicativeTorsorConstruction.Proofs

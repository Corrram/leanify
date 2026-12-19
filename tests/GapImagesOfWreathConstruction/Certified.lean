import GapImagesOfWreathConstruction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfWreathConstruction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfWreathConstruction "article.tex" using GapImagesOfWreathConstruction.Proofs

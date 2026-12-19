import GapImagesOfEtaleConstruction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfEtaleConstruction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfEtaleConstruction "article.tex" using GapImagesOfEtaleConstruction.Proofs

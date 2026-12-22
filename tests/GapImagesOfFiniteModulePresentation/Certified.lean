import GapImagesOfFiniteModulePresentation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfFiniteModulePresentation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfFiniteModulePresentation "article.tex" using GapImagesOfFiniteModulePresentation.Proofs

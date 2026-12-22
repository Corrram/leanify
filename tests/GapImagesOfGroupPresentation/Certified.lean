import GapImagesOfGroupPresentation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfGroupPresentation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfGroupPresentation "article.tex" using GapImagesOfGroupPresentation.Proofs

import GapImagesOfStarMorphism.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfStarMorphism.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfStarMorphism "article.tex" using GapImagesOfStarMorphism.Proofs

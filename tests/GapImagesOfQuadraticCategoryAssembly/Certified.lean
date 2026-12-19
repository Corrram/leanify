import GapImagesOfQuadraticCategoryAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfQuadraticCategoryAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfQuadraticCategoryAssembly "article.tex" using GapImagesOfQuadraticCategoryAssembly.Proofs

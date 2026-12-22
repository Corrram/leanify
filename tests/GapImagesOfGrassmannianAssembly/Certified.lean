import GapImagesOfGrassmannianAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfGrassmannianAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfGrassmannianAssembly "article.tex" using GapImagesOfGrassmannianAssembly.Proofs

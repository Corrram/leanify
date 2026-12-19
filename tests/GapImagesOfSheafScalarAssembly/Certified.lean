import GapImagesOfSheafScalarAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfSheafScalarAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfSheafScalarAssembly "article.tex" using GapImagesOfSheafScalarAssembly.Proofs

import GapImagesOfMultiplicativePartsAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfMultiplicativePartsAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfMultiplicativePartsAssembly "article.tex" using GapImagesOfMultiplicativePartsAssembly.Proofs

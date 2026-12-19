import GapImagesOfSemifieldInverseAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfSemifieldInverseAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfSemifieldInverseAssembly "article.tex" using GapImagesOfSemifieldInverseAssembly.Proofs

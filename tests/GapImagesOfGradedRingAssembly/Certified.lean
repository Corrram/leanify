import GapImagesOfGradedRingAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfGradedRingAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfGradedRingAssembly "article.tex" using GapImagesOfGradedRingAssembly.Proofs

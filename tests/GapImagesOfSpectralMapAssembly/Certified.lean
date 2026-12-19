import GapImagesOfSpectralMapAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfSpectralMapAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfSpectralMapAssembly "article.tex" using GapImagesOfSpectralMapAssembly.Proofs

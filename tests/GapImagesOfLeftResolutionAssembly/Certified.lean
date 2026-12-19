import GapImagesOfLeftResolutionAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfLeftResolutionAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfLeftResolutionAssembly "article.tex" using GapImagesOfLeftResolutionAssembly.Proofs

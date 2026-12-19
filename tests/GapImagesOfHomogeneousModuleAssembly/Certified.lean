import GapImagesOfHomogeneousModuleAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfHomogeneousModuleAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfHomogeneousModuleAssembly "article.tex" using GapImagesOfHomogeneousModuleAssembly.Proofs

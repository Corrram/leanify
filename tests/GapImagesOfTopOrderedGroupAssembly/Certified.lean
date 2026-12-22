import GapImagesOfTopOrderedGroupAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfTopOrderedGroupAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfTopOrderedGroupAssembly "article.tex" using GapImagesOfTopOrderedGroupAssembly.Proofs

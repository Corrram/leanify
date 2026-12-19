import GapImagesOfPermCycleAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfPermCycleAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfPermCycleAssembly "article.tex" using GapImagesOfPermCycleAssembly.Proofs

import GapImagesOfMonicRootAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfMonicRootAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfMonicRootAssembly "article.tex" using GapImagesOfMonicRootAssembly.Proofs

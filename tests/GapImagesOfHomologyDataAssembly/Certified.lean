import GapImagesOfHomologyDataAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfHomologyDataAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfHomologyDataAssembly "article.tex" using GapImagesOfHomologyDataAssembly.Proofs

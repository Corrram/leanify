import GapImagesOfAmalgamTransversalAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfAmalgamTransversalAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfAmalgamTransversalAssembly "article.tex" using GapImagesOfAmalgamTransversalAssembly.Proofs

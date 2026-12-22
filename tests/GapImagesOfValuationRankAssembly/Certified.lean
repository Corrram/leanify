import GapImagesOfValuationRankAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfValuationRankAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfValuationRankAssembly "article.tex" using GapImagesOfValuationRankAssembly.Proofs

import GapBicategoryModels.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicategoryModels.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicategoryModels "article.tex" using GapBicategoryModels.Proofs

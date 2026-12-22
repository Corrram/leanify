import GapPadicValuedModels.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPadicValuedModels.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPadicValuedModels "article.tex" using GapPadicValuedModels.Proofs

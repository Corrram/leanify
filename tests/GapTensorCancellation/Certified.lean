import GapTensorCancellation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTensorCancellation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTensorCancellation "article.tex" using GapTensorCancellation.Proofs

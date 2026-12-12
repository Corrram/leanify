import GapTensorTN1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTensorTN1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTensorTN1 "article.tex" using GapTensorTN1.Proofs

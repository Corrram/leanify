import GapTensorTN2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTensorTN2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTensorTN2 "article.tex" using GapTensorTN2.Proofs

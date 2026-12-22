import GapMonoidTensorProducts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonoidTensorProducts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonoidTensorProducts "article.tex" using GapMonoidTensorProducts.Proofs

import GapDenseHypercoverUnderlyingValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDenseHypercoverUnderlyingValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDenseHypercoverUnderlyingValues "article.tex" using GapDenseHypercoverUnderlyingValues.Proofs

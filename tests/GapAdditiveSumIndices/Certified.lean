import GapAdditiveSumIndices.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdditiveSumIndices.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdditiveSumIndices "article.tex" using GapAdditiveSumIndices.Proofs

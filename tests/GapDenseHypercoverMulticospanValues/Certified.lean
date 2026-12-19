import GapDenseHypercoverMulticospanValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDenseHypercoverMulticospanValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDenseHypercoverMulticospanValues "article.tex" using GapDenseHypercoverMulticospanValues.Proofs

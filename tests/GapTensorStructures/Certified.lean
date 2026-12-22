import GapTensorStructures.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTensorStructures.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTensorStructures "article.tex" using GapTensorStructures.Proofs

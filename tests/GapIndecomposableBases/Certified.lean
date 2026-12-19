import GapIndecomposableBases.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIndecomposableBases.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIndecomposableBases "article.tex" using GapIndecomposableBases.Proofs

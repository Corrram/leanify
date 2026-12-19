import GapPostcompositionVertices.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPostcompositionVertices.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPostcompositionVertices "article.tex" using GapPostcompositionVertices.Proofs

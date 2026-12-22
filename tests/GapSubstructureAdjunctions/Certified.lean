import GapSubstructureAdjunctions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubstructureAdjunctions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubstructureAdjunctions "article.tex" using GapSubstructureAdjunctions.Proofs

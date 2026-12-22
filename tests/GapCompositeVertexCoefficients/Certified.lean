import GapCompositeVertexCoefficients.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCompositeVertexCoefficients.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCompositeVertexCoefficients "article.tex" using GapCompositeVertexCoefficients.Proofs

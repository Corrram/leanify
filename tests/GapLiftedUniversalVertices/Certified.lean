import GapLiftedUniversalVertices.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLiftedUniversalVertices.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLiftedUniversalVertices "article.tex" using GapLiftedUniversalVertices.Proofs

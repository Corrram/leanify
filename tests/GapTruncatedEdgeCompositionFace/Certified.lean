import GapTruncatedEdgeCompositionFace.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTruncatedEdgeCompositionFace.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTruncatedEdgeCompositionFace "article.tex" using GapTruncatedEdgeCompositionFace.Proofs

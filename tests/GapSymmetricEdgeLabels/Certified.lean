import GapSymmetricEdgeLabels.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSymmetricEdgeLabels.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSymmetricEdgeLabels "article.tex" using GapSymmetricEdgeLabels.Proofs

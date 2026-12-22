import GapSearchTreeNodeSizes.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSearchTreeNodeSizes.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSearchTreeNodeSizes "article.tex" using GapSearchTreeNodeSizes.Proofs

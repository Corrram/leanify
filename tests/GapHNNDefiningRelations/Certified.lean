import GapHNNDefiningRelations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHNNDefiningRelations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHNNDefiningRelations "article.tex" using GapHNNDefiningRelations.Proofs

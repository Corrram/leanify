import GapDisjointIndexedSummands.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDisjointIndexedSummands.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDisjointIndexedSummands "article.tex" using GapDisjointIndexedSummands.Proofs

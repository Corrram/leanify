import GapDisjointDependentSums.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDisjointDependentSums.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDisjointDependentSums "article.tex" using GapDisjointDependentSums.Proofs

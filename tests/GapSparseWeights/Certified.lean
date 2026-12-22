import GapSparseWeights.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSparseWeights.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSparseWeights "article.tex" using GapSparseWeights.Proofs

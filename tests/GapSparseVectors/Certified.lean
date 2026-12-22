import GapSparseVectors.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSparseVectors.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSparseVectors "article.tex" using GapSparseVectors.Proofs

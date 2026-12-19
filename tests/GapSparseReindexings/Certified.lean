import GapSparseReindexings.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSparseReindexings.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSparseReindexings "article.tex" using GapSparseReindexings.Proofs

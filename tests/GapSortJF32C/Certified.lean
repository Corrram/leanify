import GapSortJF32C.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF32C.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF32C "article.tex" using GapSortJF32C.Proofs

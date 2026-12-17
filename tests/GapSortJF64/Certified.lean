import GapSortJF64.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF64.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF64 "article.tex" using GapSortJF64.Proofs

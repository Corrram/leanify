import GapSortJF39.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF39.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF39 "article.tex" using GapSortJF39.Proofs

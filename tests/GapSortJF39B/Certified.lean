import GapSortJF39B.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF39B.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF39B "article.tex" using GapSortJF39B.Proofs

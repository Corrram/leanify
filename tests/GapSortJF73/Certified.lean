import GapSortJF73.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF73.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF73 "article.tex" using GapSortJF73.Proofs

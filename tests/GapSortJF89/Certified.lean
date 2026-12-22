import GapSortJF89.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF89.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF89 "article.tex" using GapSortJF89.Proofs

import GapSortJF4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF4 "article.tex" using GapSortJF4.Proofs

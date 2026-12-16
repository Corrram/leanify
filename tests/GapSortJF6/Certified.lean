import GapSortJF6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF6 "article.tex" using GapSortJF6.Proofs

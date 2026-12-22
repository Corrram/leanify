import GapSortJF10.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF10.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF10 "article.tex" using GapSortJF10.Proofs

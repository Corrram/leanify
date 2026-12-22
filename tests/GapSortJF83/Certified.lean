import GapSortJF83.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF83.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF83 "article.tex" using GapSortJF83.Proofs

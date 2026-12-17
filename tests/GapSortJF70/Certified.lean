import GapSortJF70.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF70.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF70 "article.tex" using GapSortJF70.Proofs

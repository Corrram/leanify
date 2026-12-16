import GapSortJF37.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF37.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF37 "article.tex" using GapSortJF37.Proofs

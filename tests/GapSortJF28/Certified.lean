import GapSortJF28.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF28.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF28 "article.tex" using GapSortJF28.Proofs

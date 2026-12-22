import GapSortJF19.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF19.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF19 "article.tex" using GapSortJF19.Proofs

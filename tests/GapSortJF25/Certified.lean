import GapSortJF25.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF25.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF25 "article.tex" using GapSortJF25.Proofs

import GapSortJF79.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF79.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF79 "article.tex" using GapSortJF79.Proofs

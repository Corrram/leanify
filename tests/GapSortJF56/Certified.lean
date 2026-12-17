import GapSortJF56.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF56.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF56 "article.tex" using GapSortJF56.Proofs

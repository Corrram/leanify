import GapSortJF66.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF66.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF66 "article.tex" using GapSortJF66.Proofs

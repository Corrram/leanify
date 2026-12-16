import GapSortJF26.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF26.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF26 "article.tex" using GapSortJF26.Proofs

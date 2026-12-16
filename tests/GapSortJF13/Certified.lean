import GapSortJF13.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF13.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF13 "article.tex" using GapSortJF13.Proofs

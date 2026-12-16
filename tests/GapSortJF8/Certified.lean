import GapSortJF8.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF8.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF8 "article.tex" using GapSortJF8.Proofs

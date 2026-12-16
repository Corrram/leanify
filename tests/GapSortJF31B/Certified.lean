import GapSortJF31B.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF31B.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF31B "article.tex" using GapSortJF31B.Proofs

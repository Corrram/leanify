import GapSortJF31C.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF31C.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF31C "article.tex" using GapSortJF31C.Proofs

import GapSortJF36.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF36.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF36 "article.tex" using GapSortJF36.Proofs

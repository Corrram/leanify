import GapSortJF36B.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF36B.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF36B "article.tex" using GapSortJF36B.Proofs

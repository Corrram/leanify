import GapSortJF15.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF15.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF15 "article.tex" using GapSortJF15.Proofs

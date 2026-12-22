import GapSortJF40C.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF40C.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF40C "article.tex" using GapSortJF40C.Proofs

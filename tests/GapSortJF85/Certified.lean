import GapSortJF85.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF85.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF85 "article.tex" using GapSortJF85.Proofs

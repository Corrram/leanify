import GapSortJF50.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF50.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF50 "article.tex" using GapSortJF50.Proofs

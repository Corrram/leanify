import GapSortJF69.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF69.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF69 "article.tex" using GapSortJF69.Proofs

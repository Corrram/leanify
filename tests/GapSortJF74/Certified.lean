import GapSortJF74.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF74.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF74 "article.tex" using GapSortJF74.Proofs

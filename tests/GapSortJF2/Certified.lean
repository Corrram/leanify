import GapSortJF2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF2 "article.tex" using GapSortJF2.Proofs

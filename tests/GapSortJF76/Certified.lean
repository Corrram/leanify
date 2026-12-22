import GapSortJF76.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF76.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF76 "article.tex" using GapSortJF76.Proofs

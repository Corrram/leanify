import GapSortJF90.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF90.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF90 "article.tex" using GapSortJF90.Proofs

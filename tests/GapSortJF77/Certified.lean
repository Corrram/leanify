import GapSortJF77.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF77.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF77 "article.tex" using GapSortJF77.Proofs

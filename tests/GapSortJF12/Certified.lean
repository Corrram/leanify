import GapSortJF12.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF12.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF12 "article.tex" using GapSortJF12.Proofs

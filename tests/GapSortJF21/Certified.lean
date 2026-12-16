import GapSortJF21.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF21.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF21 "article.tex" using GapSortJF21.Proofs

import GapSortJF47.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF47.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF47 "article.tex" using GapSortJF47.Proofs

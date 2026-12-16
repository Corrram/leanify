import GapSortJF11.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF11.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF11 "article.tex" using GapSortJF11.Proofs

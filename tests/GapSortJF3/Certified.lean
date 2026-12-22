import GapSortJF3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF3 "article.tex" using GapSortJF3.Proofs

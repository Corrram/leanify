import GapSortJF65.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF65.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF65 "article.tex" using GapSortJF65.Proofs

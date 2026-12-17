import GapSortJF87.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF87.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF87 "article.tex" using GapSortJF87.Proofs

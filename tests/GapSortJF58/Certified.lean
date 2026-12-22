import GapSortJF58.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF58.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF58 "article.tex" using GapSortJF58.Proofs

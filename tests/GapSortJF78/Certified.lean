import GapSortJF78.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF78.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF78 "article.tex" using GapSortJF78.Proofs

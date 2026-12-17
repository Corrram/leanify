import GapSortJF72.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF72.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF72 "article.tex" using GapSortJF72.Proofs

import GapSortJF48.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF48.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF48 "article.tex" using GapSortJF48.Proofs

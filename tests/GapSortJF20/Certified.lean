import GapSortJF20.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF20.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF20 "article.tex" using GapSortJF20.Proofs

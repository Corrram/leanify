import GapSortJF30.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF30.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF30 "article.tex" using GapSortJF30.Proofs

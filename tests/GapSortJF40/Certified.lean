import GapSortJF40.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF40.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF40 "article.tex" using GapSortJF40.Proofs

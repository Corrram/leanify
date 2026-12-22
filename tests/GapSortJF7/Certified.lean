import GapSortJF7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF7 "article.tex" using GapSortJF7.Proofs

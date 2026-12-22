import GapSortJF34.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF34.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF34 "article.tex" using GapSortJF34.Proofs

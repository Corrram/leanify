import GapSortJF18.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF18.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF18 "article.tex" using GapSortJF18.Proofs

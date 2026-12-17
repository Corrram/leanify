import GapSortJF60.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF60.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF60 "article.tex" using GapSortJF60.Proofs

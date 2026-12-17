import GapSortJF88.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF88.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF88 "article.tex" using GapSortJF88.Proofs

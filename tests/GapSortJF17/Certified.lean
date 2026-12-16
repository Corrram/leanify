import GapSortJF17.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF17.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF17 "article.tex" using GapSortJF17.Proofs

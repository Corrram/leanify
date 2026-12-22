import GapSortJF68.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF68.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF68 "article.tex" using GapSortJF68.Proofs

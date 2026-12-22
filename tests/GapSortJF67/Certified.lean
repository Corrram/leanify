import GapSortJF67.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF67.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF67 "article.tex" using GapSortJF67.Proofs

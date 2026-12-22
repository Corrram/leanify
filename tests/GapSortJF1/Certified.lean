import GapSortJF1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF1 "article.tex" using GapSortJF1.Proofs

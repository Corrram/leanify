import GapSortJF14.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF14.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF14 "article.tex" using GapSortJF14.Proofs

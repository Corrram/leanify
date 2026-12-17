import GapSortJF59.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF59.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF59 "article.tex" using GapSortJF59.Proofs

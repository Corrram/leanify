import GapSortJF43.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF43.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF43 "article.tex" using GapSortJF43.Proofs

import GapSortJF16.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF16.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF16 "article.tex" using GapSortJF16.Proofs

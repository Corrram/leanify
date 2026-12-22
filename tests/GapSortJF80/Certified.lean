import GapSortJF80.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF80.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF80 "article.tex" using GapSortJF80.Proofs

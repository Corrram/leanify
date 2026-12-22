import GapSortJF54.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF54.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF54 "article.tex" using GapSortJF54.Proofs

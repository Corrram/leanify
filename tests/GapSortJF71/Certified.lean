import GapSortJF71.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF71.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF71 "article.tex" using GapSortJF71.Proofs

import GapSortJF32B.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF32B.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF32B "article.tex" using GapSortJF32B.Proofs

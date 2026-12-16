import GapSortJF32.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF32.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF32 "article.tex" using GapSortJF32.Proofs

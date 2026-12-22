import GapSortJF52.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF52.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF52 "article.tex" using GapSortJF52.Proofs

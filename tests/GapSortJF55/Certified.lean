import GapSortJF55.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF55.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF55 "article.tex" using GapSortJF55.Proofs

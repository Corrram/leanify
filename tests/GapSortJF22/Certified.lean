import GapSortJF22.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF22.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF22 "article.tex" using GapSortJF22.Proofs

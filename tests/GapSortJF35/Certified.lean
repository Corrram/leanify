import GapSortJF35.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF35.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF35 "article.tex" using GapSortJF35.Proofs

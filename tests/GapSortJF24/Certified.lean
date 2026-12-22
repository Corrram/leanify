import GapSortJF24.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF24.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF24 "article.tex" using GapSortJF24.Proofs

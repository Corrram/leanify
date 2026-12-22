import GapSortJF37B.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF37B.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF37B "article.tex" using GapSortJF37B.Proofs

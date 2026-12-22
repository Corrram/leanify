import GapSortJF35B.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortJF35B.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortJF35B "article.tex" using GapSortJF35B.Proofs

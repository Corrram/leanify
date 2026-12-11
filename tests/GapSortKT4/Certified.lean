import GapSortKT4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortKT4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortKT4 "article.tex" using GapSortKT4.Proofs

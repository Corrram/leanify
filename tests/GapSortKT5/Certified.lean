import GapSortKT5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortKT5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortKT5 "article.tex" using GapSortKT5.Proofs

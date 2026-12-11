import GapSortKT2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortKT2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortKT2 "article.tex" using GapSortKT2.Proofs

import GapSortKT3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortKT3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortKT3 "article.tex" using GapSortKT3.Proofs

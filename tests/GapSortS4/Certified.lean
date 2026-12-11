import GapSortS4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortS4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortS4 "article.tex" using GapSortS4.Proofs

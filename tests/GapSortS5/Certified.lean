import GapSortS5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortS5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortS5 "article.tex" using GapSortS5.Proofs

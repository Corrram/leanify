import GapSortKN2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortKN2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortKN2 "article.tex" using GapSortKN2.Proofs

import GapSortKN3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortKN3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortKN3 "article.tex" using GapSortKN3.Proofs

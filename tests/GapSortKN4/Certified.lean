import GapSortKN4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortKN4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortKN4 "article.tex" using GapSortKN4.Proofs

import GapSortKN1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortKN1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortKN1 "article.tex" using GapSortKN1.Proofs

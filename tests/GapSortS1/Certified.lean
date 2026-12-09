import GapSortS1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortS1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortS1 "article.tex" using GapSortS1.Proofs

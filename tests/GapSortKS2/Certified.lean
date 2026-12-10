import GapSortKS2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortKS2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortKS2 "article.tex" using GapSortKS2.Proofs

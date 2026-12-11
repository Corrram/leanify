import GapSortKS3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortKS3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortKS3 "article.tex" using GapSortKS3.Proofs

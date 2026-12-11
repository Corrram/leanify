import GapSortS3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortS3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortS3 "article.tex" using GapSortS3.Proofs

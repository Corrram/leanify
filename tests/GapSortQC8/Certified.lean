import GapSortQC8.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC8.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC8 "article.tex" using GapSortQC8.Proofs

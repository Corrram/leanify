import GapSortQC24.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC24.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC24 "article.tex" using GapSortQC24.Proofs

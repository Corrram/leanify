import GapSortQC6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC6 "article.tex" using GapSortQC6.Proofs

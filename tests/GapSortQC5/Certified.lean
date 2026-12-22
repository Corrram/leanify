import GapSortQC5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC5 "article.tex" using GapSortQC5.Proofs

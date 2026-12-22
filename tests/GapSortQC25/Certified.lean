import GapSortQC25.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC25.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC25 "article.tex" using GapSortQC25.Proofs

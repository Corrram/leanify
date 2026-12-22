import GapSortQC22.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC22.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC22 "article.tex" using GapSortQC22.Proofs

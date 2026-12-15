import GapSortQC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC1 "article.tex" using GapSortQC1.Proofs

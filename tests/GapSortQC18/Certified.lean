import GapSortQC18.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC18.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC18 "article.tex" using GapSortQC18.Proofs

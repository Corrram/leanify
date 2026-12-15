import GapSortQC14.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC14.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC14 "article.tex" using GapSortQC14.Proofs

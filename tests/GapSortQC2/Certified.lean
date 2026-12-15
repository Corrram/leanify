import GapSortQC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC2 "article.tex" using GapSortQC2.Proofs

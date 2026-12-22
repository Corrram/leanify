import GapSortQC3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC3 "article.tex" using GapSortQC3.Proofs

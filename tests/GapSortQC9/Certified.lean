import GapSortQC9.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC9.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC9 "article.tex" using GapSortQC9.Proofs

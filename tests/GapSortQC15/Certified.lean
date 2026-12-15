import GapSortQC15.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC15.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC15 "article.tex" using GapSortQC15.Proofs

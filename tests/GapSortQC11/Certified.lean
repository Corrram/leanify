import GapSortQC11.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC11.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC11 "article.tex" using GapSortQC11.Proofs

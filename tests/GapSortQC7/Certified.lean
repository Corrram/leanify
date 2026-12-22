import GapSortQC7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC7 "article.tex" using GapSortQC7.Proofs

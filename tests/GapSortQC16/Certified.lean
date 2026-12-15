import GapSortQC16.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC16.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC16 "article.tex" using GapSortQC16.Proofs

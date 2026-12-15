import GapSortQC20.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC20.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC20 "article.tex" using GapSortQC20.Proofs

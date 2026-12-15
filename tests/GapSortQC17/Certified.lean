import GapSortQC17.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC17.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC17 "article.tex" using GapSortQC17.Proofs

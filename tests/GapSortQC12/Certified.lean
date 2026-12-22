import GapSortQC12.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC12.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC12 "article.tex" using GapSortQC12.Proofs

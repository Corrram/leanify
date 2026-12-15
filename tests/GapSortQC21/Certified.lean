import GapSortQC21.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC21.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC21 "article.tex" using GapSortQC21.Proofs

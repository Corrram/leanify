import GapSortQC13.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC13.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC13 "article.tex" using GapSortQC13.Proofs

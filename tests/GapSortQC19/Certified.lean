import GapSortQC19.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC19.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC19 "article.tex" using GapSortQC19.Proofs

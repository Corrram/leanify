import GapSortQC23.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSortQC23.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSortQC23 "article.tex" using GapSortQC23.Proofs

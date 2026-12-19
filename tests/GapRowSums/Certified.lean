import GapRowSums.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRowSums.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRowSums "article.tex" using GapRowSums.Proofs

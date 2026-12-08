import GapCoveredTypes2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredTypes2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredTypes2 "article.tex" using GapCoveredTypes2.Proofs

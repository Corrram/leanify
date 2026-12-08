import GapCoveredTypes5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredTypes5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredTypes5 "article.tex" using GapCoveredTypes5.Proofs

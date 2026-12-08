import GapCoveredTypes1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredTypes1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredTypes1 "article.tex" using GapCoveredTypes1.Proofs

import GapCoveredTypes7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredTypes7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredTypes7 "article.tex" using GapCoveredTypes7.Proofs

import GapCoveredTypes3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredTypes3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredTypes3 "article.tex" using GapCoveredTypes3.Proofs

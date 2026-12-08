import GapCoveredTypes6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredTypes6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredTypes6 "article.tex" using GapCoveredTypes6.Proofs

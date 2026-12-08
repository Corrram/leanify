import GapCoveredFunctionalequations1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredFunctionalequations1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredFunctionalequations1 "article.tex" using GapCoveredFunctionalequations1.Proofs

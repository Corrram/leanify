import GapQuotientInverseArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapQuotientInverseArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapQuotientInverseArrowValues "article.tex" using GapQuotientInverseArrowValues.Proofs

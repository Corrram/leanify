import GapShrunkSieveUnderlyingArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShrunkSieveUnderlyingArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShrunkSieveUnderlyingArrowValues "article.tex" using GapShrunkSieveUnderlyingArrowValues.Proofs

import GapRestrictedCommaFunctorValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRestrictedCommaFunctorValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRestrictedCommaFunctorValues "article.tex" using GapRestrictedCommaFunctorValues.Proofs

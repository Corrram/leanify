import GapShrunkFunctorLiftValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShrunkFunctorLiftValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShrunkFunctorLiftValues "article.tex" using GapShrunkFunctorLiftValues.Proofs

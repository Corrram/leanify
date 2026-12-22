import GapCorepresentableUniversalLiftValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCorepresentableUniversalLiftValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCorepresentableUniversalLiftValues "article.tex" using GapCorepresentableUniversalLiftValues.Proofs

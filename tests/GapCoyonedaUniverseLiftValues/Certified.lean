import GapCoyonedaUniverseLiftValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoyonedaUniverseLiftValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoyonedaUniverseLiftValues "article.tex" using GapCoyonedaUniverseLiftValues.Proofs

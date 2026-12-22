import GapCoyonedaAdjunctionTransposes.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoyonedaAdjunctionTransposes.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoyonedaAdjunctionTransposes "article.tex" using GapCoyonedaAdjunctionTransposes.Proofs

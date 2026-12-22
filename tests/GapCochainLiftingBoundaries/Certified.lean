import GapCochainLiftingBoundaries.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCochainLiftingBoundaries.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCochainLiftingBoundaries "article.tex" using GapCochainLiftingBoundaries.Proofs

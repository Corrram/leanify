import GapEffectiveFamilyDescentComponent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapEffectiveFamilyDescentComponent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapEffectiveFamilyDescentComponent "article.tex" using GapEffectiveFamilyDescentComponent.Proofs

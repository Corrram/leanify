import GapSheafScalarRestrictionIdentities.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSheafScalarRestrictionIdentities.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSheafScalarRestrictionIdentities "article.tex" using GapSheafScalarRestrictionIdentities.Proofs

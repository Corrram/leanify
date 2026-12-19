import GapSchemeRestrictionIdentities.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSchemeRestrictionIdentities.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSchemeRestrictionIdentities "article.tex" using GapSchemeRestrictionIdentities.Proofs

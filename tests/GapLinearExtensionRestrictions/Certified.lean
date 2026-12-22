import GapLinearExtensionRestrictions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLinearExtensionRestrictions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLinearExtensionRestrictions "article.tex" using GapLinearExtensionRestrictions.Proofs

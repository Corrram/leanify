import GapKaroubiExtensionRestrictionComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKaroubiExtensionRestrictionComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKaroubiExtensionRestrictionComponents "article.tex" using GapKaroubiExtensionRestrictionComponents.Proofs

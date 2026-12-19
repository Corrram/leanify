import GapGroupsRecoveredFromUnits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGroupsRecoveredFromUnits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGroupsRecoveredFromUnits "article.tex" using GapGroupsRecoveredFromUnits.Proofs

import GapLocalizationRestrictionObjectValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizationRestrictionObjectValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizationRestrictionObjectValues "article.tex" using GapLocalizationRestrictionObjectValues.Proofs

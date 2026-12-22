import GapLocalRestrictionInversion.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalRestrictionInversion.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalRestrictionInversion "article.tex" using GapLocalRestrictionInversion.Proofs

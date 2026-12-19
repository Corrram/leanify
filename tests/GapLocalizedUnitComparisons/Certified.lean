import GapLocalizedUnitComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizedUnitComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizedUnitComparisons "article.tex" using GapLocalizedUnitComparisons.Proofs

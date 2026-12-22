import GapPresheafExtensionComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPresheafExtensionComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPresheafExtensionComparisons "article.tex" using GapPresheafExtensionComparisons.Proofs

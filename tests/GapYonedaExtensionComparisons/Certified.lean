import GapYonedaExtensionComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapYonedaExtensionComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapYonedaExtensionComparisons "article.tex" using GapYonedaExtensionComparisons.Proofs

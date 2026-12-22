import GapYonedaColimitComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapYonedaColimitComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapYonedaColimitComparisons "article.tex" using GapYonedaColimitComparisons.Proofs

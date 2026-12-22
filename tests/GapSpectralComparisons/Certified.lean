import GapSpectralComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpectralComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpectralComparisons "article.tex" using GapSpectralComparisons.Proofs

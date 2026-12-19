import GapFourTermComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFourTermComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFourTermComparisons "article.tex" using GapFourTermComparisons.Proofs

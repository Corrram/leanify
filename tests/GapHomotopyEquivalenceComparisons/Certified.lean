import GapHomotopyEquivalenceComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHomotopyEquivalenceComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHomotopyEquivalenceComparisons "article.tex" using GapHomotopyEquivalenceComparisons.Proofs

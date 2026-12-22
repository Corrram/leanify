import GapDescentCompositeComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDescentCompositeComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDescentCompositeComparisons "article.tex" using GapDescentCompositeComparisons.Proofs

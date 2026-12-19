import GapDenseSitePresheafComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDenseSitePresheafComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDenseSitePresheafComparisons "article.tex" using GapDenseSitePresheafComparisons.Proofs

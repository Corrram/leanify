import GapSmoothLiftComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSmoothLiftComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSmoothLiftComparisons "article.tex" using GapSmoothLiftComparisons.Proofs

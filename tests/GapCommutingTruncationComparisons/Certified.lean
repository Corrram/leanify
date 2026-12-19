import GapCommutingTruncationComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommutingTruncationComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommutingTruncationComparisons "article.tex" using GapCommutingTruncationComparisons.Proofs

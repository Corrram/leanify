import GapWhiskeredLimitComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWhiskeredLimitComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWhiskeredLimitComparisons "article.tex" using GapWhiskeredLimitComparisons.Proofs

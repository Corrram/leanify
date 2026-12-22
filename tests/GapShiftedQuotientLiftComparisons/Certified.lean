import GapShiftedQuotientLiftComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShiftedQuotientLiftComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShiftedQuotientLiftComparisons "article.tex" using GapShiftedQuotientLiftComparisons.Proofs

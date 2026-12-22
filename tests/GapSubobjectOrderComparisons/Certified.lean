import GapSubobjectOrderComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubobjectOrderComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubobjectOrderComparisons "article.tex" using GapSubobjectOrderComparisons.Proofs

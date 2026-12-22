import GapInjectiveComparisonQuotient.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInjectiveComparisonQuotient.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInjectiveComparisonQuotient "article.tex" using GapInjectiveComparisonQuotient.Proofs

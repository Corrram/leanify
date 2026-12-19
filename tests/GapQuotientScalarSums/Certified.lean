import GapQuotientScalarSums.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapQuotientScalarSums.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapQuotientScalarSums "article.tex" using GapQuotientScalarSums.Proofs

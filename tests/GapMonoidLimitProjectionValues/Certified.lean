import GapMonoidLimitProjectionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonoidLimitProjectionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonoidLimitProjectionValues "article.tex" using GapMonoidLimitProjectionValues.Proofs

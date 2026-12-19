import GapMonadHomEqualityValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonadHomEqualityValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonadHomEqualityValues "article.tex" using GapMonadHomEqualityValues.Proofs

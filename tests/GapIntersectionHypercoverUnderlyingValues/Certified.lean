import GapIntersectionHypercoverUnderlyingValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIntersectionHypercoverUnderlyingValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIntersectionHypercoverUnderlyingValues "article.tex" using GapIntersectionHypercoverUnderlyingValues.Proofs

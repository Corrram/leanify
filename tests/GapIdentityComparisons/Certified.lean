import GapIdentityComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIdentityComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIdentityComparisons "article.tex" using GapIdentityComparisons.Proofs

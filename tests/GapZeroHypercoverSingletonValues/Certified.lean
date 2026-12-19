import GapZeroHypercoverSingletonValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapZeroHypercoverSingletonValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapZeroHypercoverSingletonValues "article.tex" using GapZeroHypercoverSingletonValues.Proofs

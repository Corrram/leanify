import GapReverseProfunctorValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReverseProfunctorValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReverseProfunctorValues "article.tex" using GapReverseProfunctorValues.Proofs

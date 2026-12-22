import GapFunctorCurrying.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFunctorCurrying.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFunctorCurrying "article.tex" using GapFunctorCurrying.Proofs

import GapTypeFunctorCoproductLegs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTypeFunctorCoproductLegs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTypeFunctorCoproductLegs "article.tex" using GapTypeFunctorCoproductLegs.Proofs

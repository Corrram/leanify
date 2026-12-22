import GapTypeFunctorRangeFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTypeFunctorRangeFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTypeFunctorRangeFactorizations "article.tex" using GapTypeFunctorRangeFactorizations.Proofs

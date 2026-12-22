import GapAddMonSingletonUnitValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAddMonSingletonUnitValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAddMonSingletonUnitValues "article.tex" using GapAddMonSingletonUnitValues.Proofs

import GapMonSingletonUnitValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonSingletonUnitValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonSingletonUnitValues "article.tex" using GapMonSingletonUnitValues.Proofs

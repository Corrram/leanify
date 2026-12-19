import GapUnitaryLaxUnitValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnitaryLaxUnitValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnitaryLaxUnitValues "article.tex" using GapUnitaryLaxUnitValues.Proofs

import GapDiscreteConnectedUnitValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDiscreteConnectedUnitValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDiscreteConnectedUnitValues "article.tex" using GapDiscreteConnectedUnitValues.Proofs

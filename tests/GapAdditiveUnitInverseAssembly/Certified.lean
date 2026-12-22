import GapAdditiveUnitInverseAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdditiveUnitInverseAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdditiveUnitInverseAssembly "article.tex" using GapAdditiveUnitInverseAssembly.Proofs

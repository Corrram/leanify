import GapStrongMonoidalUnitMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStrongMonoidalUnitMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStrongMonoidalUnitMaps "article.tex" using GapStrongMonoidalUnitMaps.Proofs

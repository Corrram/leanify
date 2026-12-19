import GapBinaryFanLeftUnitMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBinaryFanLeftUnitMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBinaryFanLeftUnitMaps "article.tex" using GapBinaryFanLeftUnitMaps.Proofs

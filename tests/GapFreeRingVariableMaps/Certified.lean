import GapFreeRingVariableMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFreeRingVariableMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFreeRingVariableMaps "article.tex" using GapFreeRingVariableMaps.Proofs

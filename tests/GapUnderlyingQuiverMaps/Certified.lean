import GapUnderlyingQuiverMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnderlyingQuiverMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnderlyingQuiverMaps "article.tex" using GapUnderlyingQuiverMaps.Proofs

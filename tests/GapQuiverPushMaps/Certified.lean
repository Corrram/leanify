import GapQuiverPushMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapQuiverPushMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapQuiverPushMaps "article.tex" using GapQuiverPushMaps.Proofs

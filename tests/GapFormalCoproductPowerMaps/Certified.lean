import GapFormalCoproductPowerMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFormalCoproductPowerMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFormalCoproductPowerMaps "article.tex" using GapFormalCoproductPowerMaps.Proofs

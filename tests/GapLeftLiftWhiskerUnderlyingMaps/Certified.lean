import GapLeftLiftWhiskerUnderlyingMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftLiftWhiskerUnderlyingMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftLiftWhiskerUnderlyingMaps "article.tex" using GapLeftLiftWhiskerUnderlyingMaps.Proofs

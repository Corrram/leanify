import GapInternalAdditiveGroupIsoMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInternalAdditiveGroupIsoMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInternalAdditiveGroupIsoMaps "article.tex" using GapInternalAdditiveGroupIsoMaps.Proofs

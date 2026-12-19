import GapBifunctorLocalizationIsoMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBifunctorLocalizationIsoMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBifunctorLocalizationIsoMaps "article.tex" using GapBifunctorLocalizationIsoMaps.Proofs

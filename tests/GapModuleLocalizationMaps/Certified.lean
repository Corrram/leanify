import GapModuleLocalizationMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModuleLocalizationMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModuleLocalizationMaps "article.tex" using GapModuleLocalizationMaps.Proofs

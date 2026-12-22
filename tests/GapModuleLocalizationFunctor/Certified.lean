import GapModuleLocalizationFunctor.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModuleLocalizationFunctor.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModuleLocalizationFunctor "article.tex" using GapModuleLocalizationFunctor.Proofs

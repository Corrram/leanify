import GapLocalizationScalarEquivalences.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizationScalarEquivalences.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizationScalarEquivalences "article.tex" using GapLocalizationScalarEquivalences.Proofs

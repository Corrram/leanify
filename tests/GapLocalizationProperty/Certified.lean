import GapLocalizationProperty.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizationProperty.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizationProperty "article.tex" using GapLocalizationProperty.Proofs

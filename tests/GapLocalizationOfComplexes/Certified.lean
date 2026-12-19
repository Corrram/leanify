import GapLocalizationOfComplexes.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizationOfComplexes.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizationOfComplexes "article.tex" using GapLocalizationOfComplexes.Proofs

import GapLocalizationRightInverseReduction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalizationRightInverseReduction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalizationRightInverseReduction "article.tex" using GapLocalizationRightInverseReduction.Proofs

import GapLeftExtensionPostcompositionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftExtensionPostcompositionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftExtensionPostcompositionValues "article.tex" using GapLeftExtensionPostcompositionValues.Proofs

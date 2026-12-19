import GapKaroubiExtensionCompositionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKaroubiExtensionCompositionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKaroubiExtensionCompositionValues "article.tex" using GapKaroubiExtensionCompositionValues.Proofs

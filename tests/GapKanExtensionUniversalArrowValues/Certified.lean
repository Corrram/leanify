import GapKanExtensionUniversalArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKanExtensionUniversalArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKanExtensionUniversalArrowValues "article.tex" using GapKanExtensionUniversalArrowValues.Proofs

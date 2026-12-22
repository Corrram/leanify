import GapSubterminalSliceObjects.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubterminalSliceObjects.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubterminalSliceObjects "article.tex" using GapSubterminalSliceObjects.Proofs

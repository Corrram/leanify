import GapHeightOneCompletionMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHeightOneCompletionMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHeightOneCompletionMaps "article.tex" using GapHeightOneCompletionMaps.Proofs

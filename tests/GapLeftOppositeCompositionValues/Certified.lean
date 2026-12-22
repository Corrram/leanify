import GapLeftOppositeCompositionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftOppositeCompositionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftOppositeCompositionValues "article.tex" using GapLeftOppositeCompositionValues.Proofs

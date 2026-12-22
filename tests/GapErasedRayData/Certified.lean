import GapErasedRayData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapErasedRayData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapErasedRayData "article.tex" using GapErasedRayData.Proofs

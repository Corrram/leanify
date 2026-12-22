import GapBinaryFanSwapProjections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBinaryFanSwapProjections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBinaryFanSwapProjections "article.tex" using GapBinaryFanSwapProjections.Proofs

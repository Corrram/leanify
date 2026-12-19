import GapInjectiveResolutionSquares.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInjectiveResolutionSquares.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInjectiveResolutionSquares "article.tex" using GapInjectiveResolutionSquares.Proofs

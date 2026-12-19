import GapInjectionResolutionSquares.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInjectionResolutionSquares.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInjectionResolutionSquares "article.tex" using GapInjectionResolutionSquares.Proofs

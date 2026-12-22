import GapCochainBifunctorSquares.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCochainBifunctorSquares.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCochainBifunctorSquares "article.tex" using GapCochainBifunctorSquares.Proofs

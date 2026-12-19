import GapWithInitialCompositionConstraint.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWithInitialCompositionConstraint.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWithInitialCompositionConstraint "article.tex" using GapWithInitialCompositionConstraint.Proofs

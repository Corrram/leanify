import GapStarAlgebraGenerators.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStarAlgebraGenerators.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStarAlgebraGenerators "article.tex" using GapStarAlgebraGenerators.Proofs

import GapAlgebraicGenerators.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAlgebraicGenerators.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAlgebraicGenerators "article.tex" using GapAlgebraicGenerators.Proofs

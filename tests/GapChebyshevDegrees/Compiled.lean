import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Degrees of Chebyshev polynomials.
Regenerate the pin with

    lake exe leanify prepare tests/GapChebyshevDegrees/article.tex --lean tests/GapChebyshevDegrees/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChebyshevDegrees.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChebyshevDegrees "article.tex" "fnv1a64:1508803078bd31fb" with GapChebyshevDegrees.vocabulary

import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivariant maps and polynomial coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionProjections/article.tex --lean tests/GapActionProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionProjections "article.tex" "fnv1a64:89de88e8f2646c8f" with GapActionProjections.vocabulary

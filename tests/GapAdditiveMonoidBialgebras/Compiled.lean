import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bialgebra maps of additive group algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveMonoidBialgebras/article.tex --lean tests/GapAdditiveMonoidBialgebras/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveMonoidBialgebras.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveMonoidBialgebras "article.tex" "fnv1a64:40b1a2869d99b51c" with GapAdditiveMonoidBialgebras.vocabulary

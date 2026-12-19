import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverting parametrized transposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapParametrizedTransposes/article.tex --lean tests/GapParametrizedTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParametrizedTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParametrizedTransposes "article.tex" "fnv1a64:6da3184c90ba243d" with GapParametrizedTransposes.vocabulary

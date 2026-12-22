import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compositions of discrete monoidal functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteMonoidalCompositions/article.tex --lean tests/GapDiscreteMonoidalCompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteMonoidalCompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteMonoidalCompositions "article.tex" "fnv1a64:e297c38b456728a7" with GapDiscreteMonoidalCompositions.vocabulary

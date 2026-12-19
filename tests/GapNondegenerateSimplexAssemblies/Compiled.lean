import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An indexed family of simplicial sets and a chosen nondegenerate simplex in one member.
Regenerate the pin with

    lake exe leanify prepare tests/GapNondegenerateSimplexAssemblies/article.tex --lean tests/GapNondegenerateSimplexAssemblies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNondegenerateSimplexAssemblies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNondegenerateSimplexAssemblies "article.tex" "fnv1a64:b063c7dd953edd49" with GapNondegenerateSimplexAssemblies.vocabulary

import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Singleton structures and well-founded relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingletonStructuresData/article.tex --lean tests/GapSingletonStructuresData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingletonStructuresData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingletonStructuresData "article.tex" "fnv1a64:b2ea151ff7ddee3c" with GapSingletonStructuresData.vocabulary

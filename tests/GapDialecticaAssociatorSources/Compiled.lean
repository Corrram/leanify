import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The source map of the Dialectica associator.
Regenerate the pin with

    lake exe leanify prepare tests/GapDialecticaAssociatorSources/article.tex --lean tests/GapDialecticaAssociatorSources/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDialecticaAssociatorSources.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDialecticaAssociatorSources "article.tex" "fnv1a64:24f8ca89b4dcee65" with GapDialecticaAssociatorSources.vocabulary

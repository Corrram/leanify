import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Corepresentation by the singleton.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingletonCorepresentationValues/article.tex --lean tests/GapSingletonCorepresentationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingletonCorepresentationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingletonCorepresentationValues "article.tex" "fnv1a64:1740cb5aca43b3be" with GapSingletonCorepresentationValues.vocabulary

import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of generators.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportingGenerators/article.tex --lean tests/GapTransportingGenerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportingGenerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportingGenerators "article.tex" "fnv1a64:7e229a47661add9c" with GapTransportingGenerators.vocabulary

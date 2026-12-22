import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of generators and relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedModuleGenerators/article.tex --lean tests/GapTransportedModuleGenerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedModuleGenerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedModuleGenerators "article.tex" "fnv1a64:d246658ba9a0d9c9" with GapTransportedModuleGenerators.vocabulary

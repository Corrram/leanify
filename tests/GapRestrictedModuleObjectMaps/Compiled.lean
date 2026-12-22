import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying arrows after restriction of scalars for module objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedModuleObjectMaps/article.tex --lean tests/GapRestrictedModuleObjectMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedModuleObjectMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedModuleObjectMaps "article.tex" "fnv1a64:82bc21ff2d91bc9b" with GapRestrictedModuleObjectMaps.vocabulary

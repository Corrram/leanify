import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Assembling a natural isomorphism from its components.
Regenerate the pin with

    lake exe leanify prepare tests/GapNaturalIsomorphismAssemblyComponents/article.tex --lean tests/GapNaturalIsomorphismAssemblyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNaturalIsomorphismAssemblyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNaturalIsomorphismAssemblyComponents "article.tex" "fnv1a64:b5482a7b039e16b5" with GapNaturalIsomorphismAssemblyComponents.vocabulary

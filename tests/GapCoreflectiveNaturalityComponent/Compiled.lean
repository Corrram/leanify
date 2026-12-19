import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the coreflection counit.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoreflectiveNaturalityComponent/article.tex --lean tests/GapCoreflectiveNaturalityComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoreflectiveNaturalityComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoreflectiveNaturalityComponent "article.tex" "fnv1a64:093000e50c893511" with GapCoreflectiveNaturalityComponent.vocabulary

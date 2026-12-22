import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reassociating three functors with common domain.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductAssemblyAssociatorValues/article.tex --lean tests/GapProductAssemblyAssociatorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductAssemblyAssociatorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductAssemblyAssociatorValues "article.tex" "fnv1a64:3d8df44fca8c812e" with GapProductAssemblyAssociatorValues.vocabulary

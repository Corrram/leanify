import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The vertex map of a cocone morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoconeMorphismAssemblyValues/article.tex --lean tests/GapCoconeMorphismAssemblyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoconeMorphismAssemblyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoconeMorphismAssemblyValues "article.tex" "fnv1a64:80a77d1ab006d2e7" with GapCoconeMorphismAssemblyValues.vocabulary

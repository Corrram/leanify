import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Assembling a coslice morphism from a commutative triangle.
Regenerate the pin with

    lake exe leanify prepare tests/GapCosliceTriangleAssemblyValues/article.tex --lean tests/GapCosliceTriangleAssemblyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCosliceTriangleAssemblyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCosliceTriangleAssemblyValues "article.tex" "fnv1a64:0e027d25bb0ccde8" with GapCosliceTriangleAssemblyValues.vocabulary

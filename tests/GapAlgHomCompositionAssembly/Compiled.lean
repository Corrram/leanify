import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): AlgHomCompositionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgHomCompositionAssembly/article.tex --lean tests/GapAlgHomCompositionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgHomCompositionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgHomCompositionAssembly "article.tex" "fnv1a64:f2ac266ea756b48a" with GapAlgHomCompositionAssembly.vocabulary

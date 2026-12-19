import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of the left adjoint determined by a family of hom set equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstructedLeftAdjointValues/article.tex --lean tests/GapConstructedLeftAdjointValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstructedLeftAdjointValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstructedLeftAdjointValues "article.tex" "fnv1a64:46df57c71c42bfdf" with GapConstructedLeftAdjointValues.vocabulary

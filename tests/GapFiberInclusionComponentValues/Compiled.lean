import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusion of a functor induced on a fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberInclusionComponentValues/article.tex --lean tests/GapFiberInclusionComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberInclusionComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberInclusionComponentValues "article.tex" "fnv1a64:477fa22ac2e22068" with GapFiberInclusionComponentValues.vocabulary

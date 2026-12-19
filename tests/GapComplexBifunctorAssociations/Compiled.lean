import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reassociation of iterated total complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexBifunctorAssociations/article.tex --lean tests/GapComplexBifunctorAssociations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexBifunctorAssociations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexBifunctorAssociations "article.tex" "fnv1a64:fc6c6c4242434195" with GapComplexBifunctorAssociations.vocabulary

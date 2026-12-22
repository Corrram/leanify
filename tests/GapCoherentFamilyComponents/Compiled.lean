import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an entry of a coherent family.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoherentFamilyComponents/article.tex --lean tests/GapCoherentFamilyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoherentFamilyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoherentFamilyComponents "article.tex" "fnv1a64:84ee95858406ec13" with GapCoherentFamilyComponents.vocabulary

import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse functor for the base equivalence of Grothendieck constructions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckBaseInverseValues/article.tex --lean tests/GapGrothendieckBaseInverseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckBaseInverseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckBaseInverseValues "article.tex" "fnv1a64:1c4544942e2bdc3f" with GapGrothendieckBaseInverseValues.vocabulary

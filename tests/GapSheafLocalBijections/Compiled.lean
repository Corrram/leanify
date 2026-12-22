import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An isomorphism of sheaves of sets is locally bijective.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafLocalBijections/article.tex --lean tests/GapSheafLocalBijections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafLocalBijections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafLocalBijections "article.tex" "fnv1a64:d707b678df0861e5" with GapSheafLocalBijections.vocabulary

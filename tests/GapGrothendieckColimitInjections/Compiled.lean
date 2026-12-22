import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The injections of the colimit over the Grothendieck construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckColimitInjections/article.tex --lean tests/GapGrothendieckColimitInjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckColimitInjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckColimitInjections "article.tex" "fnv1a64:e67141030ea63f98" with GapGrothendieckColimitInjections.vocabulary

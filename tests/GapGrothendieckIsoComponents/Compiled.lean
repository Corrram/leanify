import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The base and fiber maps of a Grothendieck isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckIsoComponents/article.tex --lean tests/GapGrothendieckIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckIsoComponents "article.tex" "fnv1a64:92d665a7c814f2e8" with GapGrothendieckIsoComponents.vocabulary

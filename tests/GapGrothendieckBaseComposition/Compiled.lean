import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of a composite in the Grothendieck construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckBaseComposition/article.tex --lean tests/GapGrothendieckBaseComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckBaseComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckBaseComposition "article.tex" "fnv1a64:1e138e17ed7ab21d" with GapGrothendieckBaseComposition.vocabulary

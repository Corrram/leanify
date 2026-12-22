import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison between fiber inclusion and a Grothendieck map.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckInclusionMapComponents/article.tex --lean tests/GapGrothendieckInclusionMapComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckInclusionMapComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckInclusionMapComponents "article.tex" "fnv1a64:8e761297148b26ab" with GapGrothendieckInclusionMapComponents.vocabulary

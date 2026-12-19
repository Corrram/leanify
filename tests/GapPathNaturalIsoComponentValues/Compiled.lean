import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a family of isomorphisms from edges to paths.
Regenerate the pin with

    lake exe leanify prepare tests/GapPathNaturalIsoComponentValues/article.tex --lean tests/GapPathNaturalIsoComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPathNaturalIsoComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPathNaturalIsoComponentValues "article.tex" "fnv1a64:5d5315cdb402beb4" with GapPathNaturalIsoComponentValues.vocabulary

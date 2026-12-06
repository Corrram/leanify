import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment D: adjectives of groups and monoids (perfect, residually finite, virtually cyclic, finitely
generated), the nilpotency class and the exponent of a group, the additive order and the
multiplicity of an element, the sets of commutators and of nonunits, blocks and fixed points of an
action.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroups/article.tex --lean tests/GapGroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroups "article.tex" "fnv1a64:7ee1421d253bf15e" with GapGroups.vocabulary

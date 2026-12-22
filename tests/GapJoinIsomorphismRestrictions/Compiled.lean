import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a glued isomorphism to the left of a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinIsomorphismRestrictions/article.tex --lean tests/GapJoinIsomorphismRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinIsomorphismRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinIsomorphismRestrictions "article.tex" "fnv1a64:2a1abcbeb7c3e83a" with GapJoinIsomorphismRestrictions.vocabulary

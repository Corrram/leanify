import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of module sections under a change of rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativePresheafRestrictions/article.tex --lean tests/GapCommutativePresheafRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativePresheafRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativePresheafRestrictions "article.tex" "fnv1a64:31abc46d77f65d4b" with GapCommutativePresheafRestrictions.vocabulary

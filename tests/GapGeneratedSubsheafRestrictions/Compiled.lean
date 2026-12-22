import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a generating section into the subsheaf closure.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratedSubsheafRestrictions/article.tex --lean tests/GapGeneratedSubsheafRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratedSubsheafRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratedSubsheafRestrictions "article.tex" "fnv1a64:38f2bac8ce3e14ed" with GapGeneratedSubsheafRestrictions.vocabulary

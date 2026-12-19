import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Submodules and restriction of scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSubsheafRestrictions/article.tex --lean tests/GapModuleSubsheafRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSubsheafRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSubsheafRestrictions "article.tex" "fnv1a64:4ad9db6d72ddee0b" with GapModuleSubsheafRestrictions.vocabulary

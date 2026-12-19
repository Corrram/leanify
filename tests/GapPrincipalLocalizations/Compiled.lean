import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Specialization and restriction in principal localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrincipalLocalizations/article.tex --lean tests/GapPrincipalLocalizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrincipalLocalizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrincipalLocalizations "article.tex" "fnv1a64:857e98fc4123a780" with GapPrincipalLocalizations.vocabulary

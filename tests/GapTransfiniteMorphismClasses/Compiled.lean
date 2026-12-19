import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generating morphism classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteMorphismClasses/article.tex --lean tests/GapTransfiniteMorphismClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteMorphismClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteMorphismClasses "article.tex" "fnv1a64:be24c5bbc128ac06" with GapTransfiniteMorphismClasses.vocabulary

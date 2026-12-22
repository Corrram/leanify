import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The legs of an assembled comma isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaIsomorphismAssemblyValues/article.tex --lean tests/GapCommaIsomorphismAssemblyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaIsomorphismAssemblyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaIsomorphismAssemblyValues "article.tex" "fnv1a64:5224e4b41bdc0a29" with GapCommaIsomorphismAssemblyValues.vocabulary

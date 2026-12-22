import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of the embedding of natural automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisAutomorphismComponents/article.tex --lean tests/GapGaloisAutomorphismComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisAutomorphismComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisAutomorphismComponents "article.tex" "fnv1a64:0794efb7d1a036be" with GapGaloisAutomorphismComponents.vocabulary

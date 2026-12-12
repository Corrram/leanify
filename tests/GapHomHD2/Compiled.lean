import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about the cylinder and the path object of a complex of a preadditive category with binary biproducts and their maps, the homotopy fiber of a chain map and the mapping cocone, and the truncations of a cochain complex of an abelian category in degrees at least or at most an integer, with their projection, inclusion and the maps that a chain map induces.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomHD2/article.tex --lean tests/GapHomHD2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomHD2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomHD2 "article.tex" "fnv1a64:9a21b9bf3e697557" with GapHomHD2.vocabulary

import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

Adjectives of a module and of an algebra that are said of its structure, not of a part of it.
Regenerate the pin with

    lake exe leanify prepare tests/ModuleAdjectives/article.tex --lean tests/ModuleAdjectives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def ModuleAdjectives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article ModuleAdjectives "article.tex" "fnv1a64:389474c461e352f3" with ModuleAdjectives.vocabulary

import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`: a sentence binds a type with the classes of its noun (`Let $G$ be a group`), notation is read by the classes of the type, and a structure that the article names is a variable (`Let $\tau_1$ and $\tau_2$ be topologies on $X$`). After editing the article, run

    lake exe leanify prepare tests/Types/article.tex --lean tests/Types/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def Types.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article Types "article.tex" "fnv1a64:813a8d14d50af821" with Types.vocabulary

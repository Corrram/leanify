import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the verbs that an article defines (`We say that $x$ dominates $y$ if …`, `$x$ is said to beat $y$ if …`, in a definition `$x$ strictly dominates $y$ if …`, and without an object, `$x$ fades`): said of formulas (`$5$ dominates $3$`, `does not dominate`, `$5$ and $6$ dominate $3$ and $4$`), of every, some and no object of a noun phrase (`every positive integer dominates $0$`, `$3$ dominates every negative integer`, `no real number dominates every real number`), after `that` (`every real number that dominates $1$ …`), and of the elements of every type with the structures of the definition (the field `types`: `commutes with` of the elements of every group). After a change of the article, update the pin:

    lake exe leanify prepare tests/Verbs/article.tex --lean tests/Verbs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def Verbs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article Verbs "article.tex" "fnv1a64:c6890f3302e4f25d" with Verbs.vocabulary

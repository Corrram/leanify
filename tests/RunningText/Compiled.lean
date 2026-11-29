import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the letters that the running text binds: `Let $G$ be a group.`, `Fix $b\in(0,1)$.`, `We fix a commutative ring $R$.`, `We consider a topological space $Y$ and a continuous map $f\colon Y\to Y$.` (to the end of the section), `Throughout this section, let $a>0$ be a real number.`, `In this section, $X$ is a metric space.`, and `Throughout, $K$ denotes a field.` (to the end of the article). A result after it that uses such a letter and does not bind it has the binder as a hypothesis; a result that binds the letter has its own. Regenerate the pin with

    lake exe leanify prepare tests/RunningText/article.tex --lean tests/RunningText/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def RunningText.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article RunningText "article.tex" "fnv1a64:f0e0321e331178d4" with RunningText.vocabulary

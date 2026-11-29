import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the nouns of an article for tuples: `A dynamical system is a pair $(X,T)$ where $X$ is a compact metric space and $T\colon X\to X$ is a continuous map.`, `A pair $(X,\rho)$ is called a pointed space if …`, `A flow $(G,X,\varphi)$ consists of …`, `… is a pair $(\mathfrak{g},B)$ consisting of …`; and the sentences that bind a tuple by such a noun, `Let $(Y,S)$ be a dynamical system.`, `For every dynamical system $(X,T)$, …`, `For all flows $(H,Y,\psi)$, …`, which bind its components one by one. Regenerate the pin with

    lake exe leanify prepare tests/TupleNouns/article.tex --lean tests/TupleNouns/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TupleNouns.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TupleNouns "article.tex" "fnv1a64:09bd5bbb15c4cab5" with TupleNouns.vocabulary

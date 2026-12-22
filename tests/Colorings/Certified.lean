import Colorings.Compiled
import Leanify.Readable
import Leanify.Certify
import Leanify.Library.GraphsModel

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics Colorings "article.tex"

namespace Colorings.Proofs

theorem defined0 : wellDefined0 := trivial
theorem defined1 : wellDefined1 := trivial

theorem proof0 : obligation0 :=
  ⟨True.intro, Leanify.Graphs.linear_le_centered⟩

-- No hypothesis on the graph generates a satisfiability goal.
example : Nonempty Leanify.Graphs.Graph := ⟨Leanify.Graphs.Graph.empty⟩

end Colorings.Proofs

#leanify_certify Colorings "article.tex" using Colorings.Proofs
#print axioms Colorings.certificate

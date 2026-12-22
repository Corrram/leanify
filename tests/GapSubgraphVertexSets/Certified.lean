import GapSubgraphVertexSets.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubgraphVertexSets.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubgraphVertexSets "article.tex" using GapSubgraphVertexSets.Proofs

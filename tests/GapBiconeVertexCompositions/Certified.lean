import GapBiconeVertexCompositions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBiconeVertexCompositions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBiconeVertexCompositions "article.tex" using GapBiconeVertexCompositions.Proofs

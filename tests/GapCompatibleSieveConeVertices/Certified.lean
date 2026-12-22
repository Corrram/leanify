import GapCompatibleSieveConeVertices.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCompatibleSieveConeVertices.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCompatibleSieveConeVertices "article.tex" using GapCompatibleSieveConeVertices.Proofs

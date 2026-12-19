import GapMonadLimitConeVertexValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonadLimitConeVertexValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonadLimitConeVertexValues "article.tex" using GapMonadLimitConeVertexValues.Proofs

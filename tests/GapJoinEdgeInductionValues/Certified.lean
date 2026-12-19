import GapJoinEdgeInductionValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapJoinEdgeInductionValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapJoinEdgeInductionValues "article.tex" using GapJoinEdgeInductionValues.Proofs

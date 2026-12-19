import GapJoinLeftSumComponentValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapJoinLeftSumComponentValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapJoinLeftSumComponentValues "article.tex" using GapJoinLeftSumComponentValues.Proofs

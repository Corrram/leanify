import GapOppositeJoinUnit.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOppositeJoinUnit.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOppositeJoinUnit "article.tex" using GapOppositeJoinUnit.Proofs

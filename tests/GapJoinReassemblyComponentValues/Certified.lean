import GapJoinReassemblyComponentValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapJoinReassemblyComponentValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapJoinReassemblyComponentValues "article.tex" using GapJoinReassemblyComponentValues.Proofs

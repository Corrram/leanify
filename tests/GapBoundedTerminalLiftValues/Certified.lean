import GapBoundedTerminalLiftValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBoundedTerminalLiftValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBoundedTerminalLiftValues "article.tex" using GapBoundedTerminalLiftValues.Proofs

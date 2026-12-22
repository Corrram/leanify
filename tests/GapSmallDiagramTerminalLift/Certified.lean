import GapSmallDiagramTerminalLift.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSmallDiagramTerminalLift.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSmallDiagramTerminalLift "article.tex" using GapSmallDiagramTerminalLift.Proofs

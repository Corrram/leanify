import GapAdjoinedTerminalDiagramSupport.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjoinedTerminalDiagramSupport.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjoinedTerminalDiagramSupport "article.tex" using GapAdjoinedTerminalDiagramSupport.Proofs

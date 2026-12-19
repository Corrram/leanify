import GapDiagramCells.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDiagramCells.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDiagramCells "article.tex" using GapDiagramCells.Proofs

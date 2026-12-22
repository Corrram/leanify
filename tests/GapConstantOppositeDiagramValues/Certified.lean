import GapConstantOppositeDiagramValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapConstantOppositeDiagramValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapConstantOppositeDiagramValues "article.tex" using GapConstantOppositeDiagramValues.Proofs

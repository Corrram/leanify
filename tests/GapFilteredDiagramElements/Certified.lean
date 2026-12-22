import GapFilteredDiagramElements.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFilteredDiagramElements.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFilteredDiagramElements "article.tex" using GapFilteredDiagramElements.Proofs

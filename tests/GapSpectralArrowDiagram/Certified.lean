import GapSpectralArrowDiagram.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpectralArrowDiagram.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpectralArrowDiagram "article.tex" using GapSpectralArrowDiagram.Proofs

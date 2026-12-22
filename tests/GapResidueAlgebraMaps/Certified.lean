import GapResidueAlgebraMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapResidueAlgebraMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapResidueAlgebraMaps "article.tex" using GapResidueAlgebraMaps.Proofs

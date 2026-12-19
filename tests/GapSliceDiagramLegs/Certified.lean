import GapSliceDiagramLegs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSliceDiagramLegs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSliceDiagramLegs "article.tex" using GapSliceDiagramLegs.Proofs

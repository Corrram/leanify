import GapWalkingArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWalkingArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWalkingArrows "article.tex" using GapWalkingArrows.Proofs

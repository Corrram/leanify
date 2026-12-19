import GapRepresentableSectionLegs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRepresentableSectionLegs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRepresentableSectionLegs "article.tex" using GapRepresentableSectionLegs.Proofs

import GapIndCoconeLegs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIndCoconeLegs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIndCoconeLegs "article.tex" using GapIndCoconeLegs.Proofs

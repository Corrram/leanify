import GapCoconeCommaArrows.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoconeCommaArrows.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoconeCommaArrows "article.tex" using GapCoconeCommaArrows.Proofs

import GapArrowsToCones.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapArrowsToCones.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapArrowsToCones "article.tex" using GapArrowsToCones.Proofs

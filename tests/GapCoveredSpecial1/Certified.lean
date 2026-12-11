import GapCoveredSpecial1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredSpecial1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredSpecial1 "article.tex" using GapCoveredSpecial1.Proofs

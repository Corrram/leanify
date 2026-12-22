import GapFiniteGaloisTowerRestrictions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteGaloisTowerRestrictions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteGaloisTowerRestrictions "article.tex" using GapFiniteGaloisTowerRestrictions.Proofs

import GapGrothendieckPullbackCoconeLegs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGrothendieckPullbackCoconeLegs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGrothendieckPullbackCoconeLegs "article.tex" using GapGrothendieckPullbackCoconeLegs.Proofs

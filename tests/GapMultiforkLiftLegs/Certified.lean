import GapMultiforkLiftLegs.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMultiforkLiftLegs.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMultiforkLiftLegs "article.tex" using GapMultiforkLiftLegs.Proofs

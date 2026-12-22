import GapCoalgebraForgetfulUnits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoalgebraForgetfulUnits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoalgebraForgetfulUnits "article.tex" using GapCoalgebraForgetfulUnits.Proofs
